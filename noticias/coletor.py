#!/usr/bin/env python3
"""Coletor de notícias de carros do PossantMatch (só Python 3 stdlib).

Lê fontes.json, baixa cada feed RSS/Atom/RDF (15 s por feed; falha de um não
derruba os outros), filtra, limpa HTML, remove duplicados/patrocinados/antigos,
traduz títulos internacionais (MyMemory, sem chave, com cache por URL) e grava
noticias.json ao lado deste arquivo. Se os itens não mudaram, o arquivo não é
reescrito (o commit do GitHub Action só acontece quando há novidade).
"""
import datetime as dt
import gzip
import hashlib
import html
import json
import os
import re
import ssl
import sys
import time
import unicodedata
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from email.utils import parsedate_to_datetime

AQUI = os.path.dirname(os.path.abspath(__file__))
ARQ_FONTES = os.path.join(AQUI, "fontes.json")
ARQ_SAIDA = os.path.join(AQUI, "noticias.json")
ARQ_CACHE = os.path.join(AQUI, "cache_trad.json")

TIMEOUT = 15
MAX_ITENS = 160
MAX_INT = 45                 # teto de itens internacionais, para o Brasil não sumir
MAX_DIAS = 21
MAX_RESUMO = 200
MAX_RESUMO_CC = 300          # Agência Brasil (CC BY 4.0) pode um pouco mais
MAX_TRAD_POR_RODADA = 60     # protege o limite diário anônimo do MyMemory
UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/126 Safari/537.36 PossantMatchNoticias/1.0")

# Palavras de carro/trânsito para fontes gerais (filtro: "auto").
FILTRO_AUTO = (
    r"\b(carros?|automove(l|is)|automotiv\w*|veiculos?|veicular|transito|"
    r"combustive(l|is)|gasolina|etanol|diesel|gnv|postos? de combustivel|"
    r"cnh|habilitacao|ipva|detran\w*|senatran|contran|denatran|"
    r"montadoras?|emplacament\w*|fenabrave|anfavea|recall|"
    r"motoristas?|motociclet\w*|motociclistas?|motos|rodizio|"
    r"rodovias?|pedagios?|multas? de transito|"
    r"carros? eletricos?|veiculos? eletricos?|carros? hibridos?|"
    r"programa mover|aplicativos? de transporte)\b"
)
# Itens patrocinados / publieditoriais / ofertas: descartados.
PATROCINADO = (
    r"publieditorial|patrocinad|conteudo de marca|conteudo patrocinado|"
    r"oferecido por|em parceria com|\bofertas?\b|\bcupo(m|ns)\b|black friday|"
    r"\bsponsored\b|\bpartner content\b|\bdeals?\b|\bpromo(cao|code)\b|"
    r"\bad\b:|\[ad\]|advertorial|\bshopping\b|\bcompre\b|\bmelhores precos\b"
)

NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "media": "http://search.yahoo.com/mrss/",
    "content": "http://purl.org/rss/1.0/modules/content/",
    "dc": "http://purl.org/dc/elements/1.1/",
    "rss1": "http://purl.org/rss/1.0/",
}
MESES_PT = {"jan": "Jan", "fev": "Feb", "mar": "Mar", "abr": "Apr", "mai": "May",
            "jun": "Jun", "jul": "Jul", "ago": "Aug", "set": "Sep", "out": "Oct",
            "nov": "Nov", "dez": "Dec"}
DIAS_PT = {"seg": "Mon", "ter": "Tue", "qua": "Wed", "qui": "Thu", "sex": "Fri",
           "sab": "Sat", "sáb": "Sat", "dom": "Sun"}


def _contexto_ssl():
    """Verificação TLS normal; se o Python não achar CAs (python.org no macOS),
    usa o pacote de certificados do sistema."""
    ctx = ssl.create_default_context()
    vp = ssl.get_default_verify_paths()
    if not ((vp.cafile and os.path.exists(vp.cafile)) or (vp.capath and os.path.isdir(vp.capath)
                                                          and os.listdir(vp.capath))):
        for c in ("/etc/ssl/cert.pem", "/etc/ssl/certs/ca-certificates.crt"):
            if os.path.exists(c):
                ctx.load_verify_locations(c)
                break
    return ctx


SSL_CTX = _contexto_ssl()


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def sem_acento(s):
    return "".join(c for c in unicodedata.normalize("NFD", s or "")
                   if unicodedata.category(c) != "Mn").lower()


def norm_titulo(s):
    return re.sub(r"[^a-z0-9]+", " ", sem_acento(s)).strip()


def limpa_html(s):
    if not s:
        return ""
    s = re.sub(r"(?is)<(script|style|figure|figcaption)[^>]*>.*?</\1>", " ", s)
    s = re.sub(r"(?s)<[^>]+>", " ", s)
    s = html.unescape(html.unescape(s))
    s = s.replace("\xa0", " ")
    s = re.sub(r"\s+", " ", s).strip()
    # rodapés típicos de WordPress
    s = re.sub(r"\s*(The post .{0,300}? appeared first on .*|O post .{0,300}? apareceu primeiro em .*)$",
               "", s, flags=re.I)
    s = re.sub(r"\s*((Leia mais|Continue lendo|Read more)\s*[:.…»>]*|\[(…|\.\.\.)\])\s*$",
               "", s, flags=re.I).strip()
    return s


def corta(s, n):
    if len(s) <= n:
        return s
    c = s[: n - 1]
    if " " in c:
        c = c[: c.rfind(" ")]
    return c.rstrip(" ,;:.-–—") + "…"


def baixa(url, timeout=TIMEOUT):
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml;q=0.9, */*;q=0.8",
        "Accept-Encoding": "gzip, deflate",
        "Accept-Language": "pt-BR,pt;q=0.9,en;q=0.8",
    })
    with urllib.request.urlopen(req, timeout=timeout, context=SSL_CTX) as r:
        dados = r.read()
        enc = (r.headers.get("Content-Encoding") or "").lower()
        charset = r.headers.get_content_charset()
    if dados[:2] == b"\x1f\x8b" or enc == "gzip":
        dados = gzip.decompress(dados)
    elif enc == "deflate":
        try:
            dados = zlib.decompress(dados)
        except zlib.error:
            dados = zlib.decompress(dados, -zlib.MAX_WBITS)
    return dados, charset


ENT_XML = {"amp", "lt", "gt", "quot", "apos"}


def prepara_xml(dados, charset):
    """Devolve bytes UTF-8 parseáveis pelo ElementTree."""
    cab = dados[:200].lower()
    m = re.search(rb'encoding=["\']([\w\-]+)', cab)
    enc = (m.group(1).decode() if m else None) or charset or "utf-8"
    try:
        txt = dados.decode(enc, errors="replace")
    except LookupError:
        txt = dados.decode("utf-8", errors="replace")
    txt = txt.lstrip("\ufeff \r\n\t")
    txt = re.sub(r"^<\?xml[^>]*\?>", "", txt).lstrip()
    # entidades HTML (&nbsp; etc.) não existem em XML -> numéricas
    def ent(mo):
        nome = mo.group(1)
        if nome in ENT_XML:
            return mo.group(0)
        u = html.unescape("&%s;" % nome)
        return u if u != "&%s;" % nome else "&amp;%s;" % nome
    txt = re.sub(r"&([A-Za-z][A-Za-z0-9]*);", ent, txt)
    txt = re.sub(r"&(?![A-Za-z][A-Za-z0-9]*;|#\d+;|#x[0-9A-Fa-f]+;)", "&amp;", txt)
    txt = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", txt)
    return txt.encode("utf-8")


def le_data(s):
    if not s:
        return None
    s = s.strip()
    try:
        d = parsedate_to_datetime(s)
    except (TypeError, ValueError, IndexError):
        d = None
    if d is None:
        t = s
        for pt, en in MESES_PT.items():
            t = re.sub(r"\b%s\w*\b" % pt, en, t, flags=re.I)
        for pt, en in DIAS_PT.items():
            t = re.sub(r"^%s\w*" % pt, en, t, flags=re.I)
        try:
            d = parsedate_to_datetime(t)
        except (TypeError, ValueError, IndexError):
            d = None
    if d is None:
        try:
            d = dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
        except ValueError:
            return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=dt.timezone.utc)
    return d.astimezone(dt.timezone.utc)


def txt(el, *caminhos):
    for c in caminhos:
        x = el.find(c, NS)
        if x is not None and (x.text or "").strip():
            return x.text.strip()
    return ""


def imagem_de(el, html_bruto):
    for c in ("media:content", "media:thumbnail", "media:group/media:content"):
        for x in el.findall(c, NS):
            u = x.get("url")
            tipo = (x.get("type") or x.get("medium") or "image").lower()
            if u and ("image" in tipo or re.search(r"\.(jpe?g|png|webp|gif)", u, re.I)):
                return u
    for x in el.findall("enclosure"):
        if (x.get("type") or "").startswith("image") and x.get("url"):
            return x.get("url")
    x = el.find("imagem-destaque")
    if x is not None and (x.text or "").strip():
        return x.text.strip()
    for m in re.finditer(r"""<img[^>]+src=["']([^"']+)["']""", html_bruto or "", re.I):
        u = html.unescape(m.group(1))
        if re.search(r"ebc\.(png|gif)|pixel|1x1|feeds\.feedburner|gravatar", u, re.I):
            continue
        return u
    return None


def parse_feed(dados, charset):
    raiz = ET.fromstring(prepara_xml(dados, charset))
    tag = raiz.tag.lower()
    itens = []
    if tag.endswith("feed"):  # Atom
        for e in raiz.findall("atom:entry", NS):
            link = ""
            for l in e.findall("atom:link", NS):
                if l.get("rel", "alternate") == "alternate":
                    link = l.get("href", "")
                    break
            corpo = txt(e, "atom:summary", "atom:content")
            itens.append(dict(titulo=txt(e, "atom:title"), url=link, html=corpo,
                              data=txt(e, "atom:published", "atom:updated"),
                              cats=[c.get("term", "") for c in e.findall("atom:category", NS)],
                              imagem=imagem_de(e, corpo)))
    else:
        els = raiz.findall("./channel/item") or raiz.findall(".//item") \
            or raiz.findall("rss1:item", NS)
        for e in els:
            titulo = txt(e, "title", "rss1:title")
            link = txt(e, "link", "rss1:link", "guid") or e.get(
                "{http://www.w3.org/1999/02/22-rdf-syntax-ns#}about", "")
            corpo = txt(e, "description", "rss1:description")
            cheio = txt(e, "content:encoded")
            itens.append(dict(titulo=titulo, url=link, html=corpo or cheio,
                              data=txt(e, "pubDate", "dc:date", "atom:updated"),
                              cats=[(c.text or "") for c in e.findall("category")],
                              imagem=imagem_de(e, (corpo or "") + (cheio or ""))))
    return itens


def id_de(url):
    return hashlib.sha1(url.encode("utf-8")).hexdigest()[:16]


def carrega_json(caminho, padrao):
    try:
        with open(caminho, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return padrao


class Tradutor:
    URL = "https://api.mymemory.translated.net/get"

    def __init__(self):
        self.cache = carrega_json(ARQ_CACHE, {})
        self.bloqueado = False
        self.falhas = 0
        self.feitas = 0
        self.do_cache = 0

    def _falhou(self):
        # insiste em até 3 falhas (com pausa) antes de desistir nesta rodada
        self.falhas += 1
        self.bloqueado = self.falhas >= 3
        time.sleep(4)

    def traduz(self, url, titulo):
        c = self.cache.get(url)
        if c and c.get("o") == titulo and c.get("t"):
            self.do_cache += 1
            return c["t"], True
        if self.bloqueado or self.feitas >= MAX_TRAD_POR_RODADA:
            return titulo, False
        q = urllib.parse.urlencode({"q": titulo[:450], "langpair": "en|pt-BR"})
        try:
            req = urllib.request.Request(self.URL + "?" + q, headers={"User-Agent": UA})
            with urllib.request.urlopen(req, timeout=TIMEOUT, context=SSL_CTX) as r:
                j = json.loads(r.read().decode("utf-8"))
            self.feitas += 1
            t = html.unescape(((j.get("responseData") or {}).get("translatedText") or "")).strip()
            if j.get("quotaFinished") or str(j.get("responseStatus")) != "200" \
                    or not t or "MYMEMORY WARNING" in t.upper() or "QUERY LENGTH LIMIT" in t.upper():
                self._falhou()
                log("  tradução indisponível:", j.get("responseDetails") or t[:120])
                return titulo, False
            time.sleep(0.3)
            self.cache[url] = {"o": titulo, "t": t}
            return t, True
        except Exception as e:  # noqa: BLE001
            self._falhou()
            log("  tradução falhou:", repr(e)[:160])
            return titulo, False

    def salva(self, urls_vivas):
        # mantém só traduções de itens ainda presentes nos feeds (cache não cresce sem fim)
        novo = {u: v for u, v in self.cache.items() if u in urls_vivas}
        with open(ARQ_CACHE, "w", encoding="utf-8") as f:
            json.dump(novo, f, ensure_ascii=False, indent=0, sort_keys=True)


def coleta():
    cfg = carrega_json(ARQ_FONTES, {})
    agora = dt.datetime.now(dt.timezone.utc)
    limite = agora - dt.timedelta(days=MAX_DIAS)
    re_patro = re.compile(PATROCINADO)
    candidatos, urls_vivas, relatorio = [], set(), []

    for f in cfg.get("fontes", []):
        if not f.get("ativo", True):
            continue
        nome, url = f["nome"], f["url"]
        try:
            dados, charset = baixa(url)
            brutos = parse_feed(dados, charset)
        except Exception as e:  # noqa: BLE001  feed fora do ar não derruba o resto
            log("FALHOU  %-22s %s  (%s)" % (nome, url, repr(e)[:120]))
            relatorio.append({"fonte": nome, "url": url, "ok": False, "erro": repr(e)[:200], "itens": 0})
            continue
        try:
            filtro = f.get("filtro")
            re_filtro = re.compile(FILTRO_AUTO if filtro == "auto" else filtro) if filtro else None
            re_excl = re.compile(f["excluir"]) if f.get("excluir") else None
            aceitos = []
            for b in brutos:
                titulo = limpa_html(b["titulo"])
                link = (b["url"] or "").strip()
                if not titulo or not link.startswith("http"):
                    continue
                urls_vivas.add(link)
                d = le_data(b["data"])
                if d is None or d < limite or d > agora + dt.timedelta(hours=6):
                    continue
                resumo_cheio = limpa_html(b["html"])
                base = sem_acento(" ".join([titulo, resumo_cheio[:400], " ".join(b["cats"])]))
                if re_patro.search(base) or re.search(r"/(publieditorial|patrocinado|sponsored|deals?|ofertas?|shopping)/", link, re.I):
                    continue
                if re_filtro:
                    # fonte geral: palavra de carro no título, ou 2+ palavras distintas no começo do texto
                    no_titulo = re_filtro.search(sem_acento(titulo))
                    no_texto = {m.group(0) for m in re_filtro.finditer(sem_acento(resumo_cheio[:300]))}
                    if not no_titulo and len(no_texto) < 2:
                        continue
                if re_excl and re_excl.search(sem_acento(titulo + " " + " ".join(b["cats"]))):
                    continue
                cc = f.get("licenca") == "CC BY 4.0"
                resumo = corta(resumo_cheio, MAX_RESUMO_CC if cc else MAX_RESUMO)
                if norm_titulo(resumo).startswith(norm_titulo(titulo)) and len(resumo) <= len(titulo) + 5:
                    resumo = ""
                aceitos.append({
                    "id": id_de(link),
                    "titulo": titulo,
                    "resumo": resumo,
                    "url": link,
                    "fonte": nome,
                    "pais": f.get("pais", "BR"),
                    "data": d.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
                    "licenca": "CC BY 4.0" if cc else "link",
                    "imagem": b["imagem"] or None,
                    "traduzido": False,
                    "_d": d,
                })
            aceitos.sort(key=lambda x: x["_d"], reverse=True)
            aceitos = aceitos[: int(f.get("max_itens", 10))]
            log("ok      %-22s %3d no feed -> %2d aceitos  %s" % (nome, len(brutos), len(aceitos), url))
            relatorio.append({"fonte": nome, "url": url, "ok": True, "no_feed": len(brutos), "itens": len(aceitos)})
            candidatos.extend(aceitos)
        except Exception as e:  # noqa: BLE001  item estranho numa fonte não derruba as outras
            log("FALHOU  %-22s %s  (%s)" % (nome, url, repr(e)[:120]))
            relatorio.append({"fonte": nome, "url": url, "ok": False, "erro": repr(e)[:200], "itens": 0})

    # mantém itens da rodada anterior ainda dentro de 21 dias (feeds só mostram os últimos N),
    # desde que a fonte continue ativa e o item não tenha voltado nesta rodada
    antigo = carrega_json(ARQ_SAIDA, {})
    ativas = {f["nome"] for f in cfg.get("fontes", []) if f.get("ativo", True)}
    excl_por_fonte = {f["nome"]: re.compile(f["excluir"]) for f in cfg.get("fontes", []) if f.get("excluir")}
    urls_novas = {c["url"] for c in candidatos}
    for it in antigo.get("itens", []):
        d = le_data(it.get("data"))
        if d and d >= limite and it.get("fonte") in ativas and it.get("url") not in urls_novas \
                and not re_patro.search(sem_acento(it.get("titulo", ""))) \
                and not (it["fonte"] in excl_por_fonte
                         and excl_por_fonte[it["fonte"]].search(sem_acento(it.get("titulo", "")).lower())):
            velho = dict(it)
            velho["_d"] = d
            candidatos.append(velho)

    # duplicados (mesmo título normalizado ou mesma URL) – fica o mais antigo/original
    candidatos.sort(key=lambda x: x["_d"])
    vistos_t, vistos_u, unicos = set(), set(), []
    for it in candidatos:
        k = norm_titulo(it["titulo"])
        if k in vistos_t or it["url"] in vistos_u:
            continue
        vistos_t.add(k)
        vistos_u.add(it["url"])
        unicos.append(it)
    unicos.sort(key=lambda x: x["_d"], reverse=True)
    n_int, dosados = 0, []
    for it in unicos:
        if it["pais"] == "INT":
            n_int += 1
            if n_int > MAX_INT:
                continue
        dosados.append(it)
    unicos = dosados
    final = unicos[:MAX_ITENS]
    # reserva até 8 vagas para conteúdo livre (CC BY 4.0, ex.: Agência Brasil) dos 21 dias,
    # que senão some atrás do volume dos sites de carro
    livres = [x for x in unicos[MAX_ITENS:] if x["licenca"] == "CC BY 4.0"]
    ja = sum(1 for x in final if x["licenca"] == "CC BY 4.0")
    for x in livres[: max(0, 8 - ja)]:
        for k in range(len(final) - 1, -1, -1):
            if final[k]["licenca"] != "CC BY 4.0":
                final[k] = x
                break
    final.sort(key=lambda x: x["_d"], reverse=True)

    trad = Tradutor()
    for it in final:
        if it["pais"] == "INT" and not it.get("traduzido"):
            t, ok = trad.traduz(it["url"], it["titulo"])
            if ok:
                it["titulo_original"] = it["titulo"]
                it["titulo"] = t
                it["traduzido"] = True
        del it["_d"]
    trad.salva(urls_vivas)
    # só publica em português: o que não foi traduzido fica para a próxima rodada
    espera = sum(1 for x in final if x["pais"] == "INT" and not x["traduzido"])
    final = [x for x in final if x["pais"] != "INT" or x["traduzido"]]
    log("aguardando tradução: %d" % espera)
    log("traduções: %d novas, %d do cache%s" % (trad.feitas, trad.do_cache,
                                                 " (serviço bloqueado nesta rodada)" if trad.bloqueado else ""))

    saida = {"gerado": agora.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
             "itens": final}
    if not any(r["ok"] for r in relatorio):
        log("nenhuma fonte respondeu: noticias.json anterior mantido")
    elif antigo.get("itens") == final:
        log("sem mudança nos itens: noticias.json mantido")
    else:
        tmp = ARQ_SAIDA + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fo:
            json.dump(saida, fo, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, ARQ_SAIDA)
        log("gravado %s: %d itens, %d bytes" % (ARQ_SAIDA, len(final), os.path.getsize(ARQ_SAIDA)))
    return relatorio, final


if __name__ == "__main__":
    rel, itens = coleta()
    if not any(r["ok"] for r in rel):
        sys.exit("nenhuma fonte respondeu")
