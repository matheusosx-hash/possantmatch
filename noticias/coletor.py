#!/usr/bin/env python3
"""Coletor de notícias de carros do PossantMatch (só Python 3 stdlib).

Lê fontes.json, baixa cada feed RSS/Atom/RDF (15 s por feed; falha de um não
derruba os outros), filtra, limpa HTML, remove duplicados/patrocinados/antigos,
mantém os títulos do mundo no inglês original, ordena essas notícias por
relevância (campo "relev", 1 = mais relevante) e grava noticias.json ao lado deste arquivo. Se os itens não mudaram, o arquivo não é
reescrito (o commit do GitHub Action só acontece quando há novidade).
"""
import http.client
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
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from email.utils import parsedate_to_datetime

AQUI = os.path.dirname(os.path.abspath(__file__))
ARQ_FONTES = os.path.join(AQUI, "fontes.json")
ARQ_SAIDA = os.path.join(AQUI, "noticias.json")

TIMEOUT = 15
MAX_ITENS = 160
MAX_INT = 90                 # notícias do mundo, à parte das do Brasil
MAX_DIAS = 21
MAX_RESUMO = 200
MAX_RESUMO_CC = 300          # Agência Brasil (CC BY 4.0) pode um pouco mais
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
    return re.sub(r"[\W_]+", " ", sem_acento(s)).strip()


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
    """Conexão que cai no meio ganha mais duas tentativas; recusa do site (HTTPError) não."""
    for i in range(3):
        try:
            return _baixa(url, timeout)
        except (http.client.HTTPException, ConnectionError):
            if i == 2:
                raise
            time.sleep(2)


def _baixa(url, timeout=TIMEOUT):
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
        t = re.sub(r"^[^\W\d]+\.?,\s*", "", s)
        for pt, en in MESES_PT.items():
            t = re.sub(r"\b%s\w*\b" % pt, en, t, flags=re.I)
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


# ---------------- notícias do mundo (em inglês): assunto e relevância ----------------
MARCAS = {k: k for k in (
    "toyota honda nissan mazda subaru suzuki mitsubishi lexus infiniti acura hyundai kia genesis "
    "volkswagen audi porsche bmw mercedes opel mini ford chevrolet cadillac gmc buick tesla rivian lucid "
    "jeep dodge chrysler ram fiat peugeot citroen renault dacia alpine abarth lancia maserati ferrari "
    "lamborghini bugatti bentley mclaren jaguar volvo polestar skoda seat cupra byd nio xpeng zeekr geely "
    "chery gwm haval xiaomi leapmotor omoda jaecoo avatr aito deepal denza changan saic hongqi stellantis "
    "smart togg vinfast foton isuzu daihatsu proton perodua vauxhall pagani koenigsegg waymo tata mahindra").split()}
MARCAS.update({"vw": "volkswagen", "gm": "chevrolet", "chevy": "chevrolet", "corvette": "chevrolet",
               "mg": "saic", "rolls": "rolls-royce", "aston": "aston-martin", "alfa": "alfa-romeo",
               "defender": "land-rover", "rover": "land-rover", "cybercab": "tesla", "cybertruck": "tesla"})
GRANDES = set("toyota honda volkswagen hyundai kia ford chevrolet tesla byd bmw mercedes audi renault fiat "
              "peugeot jeep nissan volvo porsche ferrari stellantis xiaomi geely gwm chery".split())
RE_CARRO_MUNDO = re.compile(
    r"\b(cars?|suvs?|crossovers?|sedans?|hatch\w*|wagons?|coupes?|roadster|supercars?|hypercars?|pick-?ups?|trucks?|"
    r"vehicles?|drivers?|driving|motorists?|auto(s|makers?|motive)?|evs?|phevs?|hybrids?|robotaxis?|petrol|diesel|"
    r"gas prices|tires?|tyres?|charg(er|ers|ing)|v6|v8|v12|horsepower|awd)\b")
RE_FORA = re.compile(r"\b(motorcycles?|motorbikes?|scooters?|\d{2,3}cc|e-?bikes?|bicycles?|lawn ?mowers?|obituary|lego|"
                     r"hot wheels|toys?|quiz|podcast|newsletter|gift guide|black friday|prime day|power stations?|solar generators?)\b|"
                     r"deal of the day|green deals|best deals|% off|coupon|qotw")
RE_LANC = re.compile(r"\b(reveal\w*|unveil\w*|debut\w*|launch\w*|teas\w+|facelift\w*|spied|spy shots?|first look|"
                     r"all-new|concept|official(ly)?|confirm\w*|will be called)\b")
RE_SEG = re.compile(r"\b(recall\w*|nhtsa|euro ncap|crash tests?|investigation|probe|fire risk|defects?)\b")
RE_NEGOCIO = re.compile(r"\b(sales|tariffs?|factory|plant|production|exports?|ban|bans|banned|subsid\w+|emissions|"
                        r"batter(y|ies)|autonomous|self-driving|robotaxis?|merger|bankrupt\w*|layoffs?)\b")
RE_FORTE = re.compile(r"\b(world'?s? first|record|biggest|best-selling|ends? production|discontinu\w*|bankrupt\w*|"
                      r"merger|acqui(res?|red|sition)|tariffs?|recalls?|ban(s|ned)?)\b")
RE_FRACO = re.compile(r"\b(review|reviewed|gallery|auction\w*|for sale|bring a trailer|police|cops?|arrest\w*|stolen|thief|thieves|"
                      r"crashe[sd]|would you|dealer(ship)?|barn find|restor\w+|nostalg\w*|podcast|used|lease|worst|quiz|"
                      r"f1|formula 1|nascar|motogp|wec|rally|le mans|dakar|verstappen|hamilton|how to|things to know)\b|\?$|\$\d{1,2},\d{3}\b")
STOP = set("the and for with from this that its new will your you are was has have can what why how when who car cars suv "
           "suvs truck trucks electric hybrid first more than but not all just gets get could may into over about after "
           "year years price prices sales range battery model models plug-in ev evs phev awd china chinese europe european "
           "american america review test drive driven here 2025 2026 2027 2028 2029 most best back next long wheel luxury "
           "sports sport edition world global family pickup sedan crossover coupe launch launches recall recalls production "
           "debuts revealed official brand auto look looks like makes make made still only sold every now down brings name "
           "their they off out one two three gen variant market".split())


def marcas_de(titulo):
    return {MARCAS[w] for w in re.findall(r"\b[a-z]+\b", sem_acento(titulo)) if w in MARCAS}


def fala_de_carro(titulo):
    """Feeds do mundo misturam assuntos: só passa título sobre carro."""
    t = sem_acento(titulo)
    return not RE_FORA.search(t) and bool(marcas_de(titulo) or RE_CARRO_MUNDO.search(t))


def palavras_chave(titulo):
    t = re.sub(r"[’']s\b", "", sem_acento(titulo))
    out = {w.strip(".-") for w in re.findall(r"[a-z0-9][a-z0-9.\-]*", t)}
    return {w for w in out if (len(w) > 2 or w in ("up", "id")) and not w.isdigit() and w not in STOP and w not in MARCAS}


def ordena_mundo(itens, por_nome, agora):
    """Relevância = quantos sites deram o mesmo assunto + novidade + peso do assunto, da marca
    e da fonte. Depois alterna fontes e marcas, e não repete o mesmo assunto no topo."""
    for it in itens:
        it["_m"], it["_n"] = marcas_de(it["titulo"]), palavras_chave(it["titulo"])
    for it in itens:
        fontes, it["_irmaos"] = {it["fonte"]}, set()
        for o in itens:
            if o is it or abs((o["_d"] - it["_d"]).total_seconds()) > 3 * 86400:
                continue
            comuns = it["_n"] & o["_n"]
            if it["_m"] & o["_m"] and (len(comuns) >= 2 or any(re.search(r"\d", w) or w in ("up", "id") for w in comuns)):
                fontes.add(o["fonte"])
                it["_irmaos"].add(o["id"])
        it["sites"] = len(fontes)
        t = sem_acento(it["titulo"])
        horas = max(0.0, (agora - it["_d"]).total_seconds() / 3600)
        p = 5 * 0.5 ** (horas / 30) + 1.5 * min(4, it["sites"] - 1)
        p += float(por_nome.get(it["fonte"], {}).get("peso", 1))
        p += 0.8 if it["_m"] & GRANDES else (0.3 if it["_m"] else 0)
        p += 0.9 if RE_LANC.search(t) or RE_SEG.search(t) else 0
        p += 0.6 if RE_NEGOCIO.search(t) else 0
        p += 1.0 if RE_FORTE.search(t) else 0
        p -= 2.2 if RE_FRACO.search(t) else 0
        it["_p"] = p
    resto, saida = list(itens), []
    while resto:
        ult, postos = saida[-8:], {x["id"] for x in saida}

        def nota(x):
            return (x["_p"] - 0.9 * sum(y["fonte"] == x["fonte"] for y in ult)
                    - 0.7 * sum(bool(y["_m"] & x["_m"]) for y in ult)
                    - (6 if x["_irmaos"] & postos else 0))
        m = max(resto, key=nota)
        resto.remove(m)
        saida.append(m)
    for i, it in enumerate(saida, 1):
        it["relev"] = i
    for it in saida:
        for k in ("_m", "_n", "_p", "_irmaos"):
            it.pop(k, None)
    return saida


def coleta():
    cfg = carrega_json(ARQ_FONTES, {})
    agora = dt.datetime.now(dt.timezone.utc)
    limite = agora - dt.timedelta(days=MAX_DIAS)
    re_patro = re.compile(PATROCINADO)
    candidatos, relatorio = [], []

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
                if f.get("pais") == "INT" and not fala_de_carro(titulo):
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
            velho = {k: v for k, v in it.items() if k not in ("traduzido", "titulo_original", "relev", "sites", "temas")}
            if it.get("titulo_original"):
                velho["titulo"] = it["titulo_original"]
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
    por_nome = {f["nome"]: f for f in cfg.get("fontes", [])}
    mundo = ordena_mundo([x for x in unicos if x["pais"] == "INT"], por_nome, agora)[:MAX_INT]
    unicos = [x for x in unicos if x["pais"] != "INT"]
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

    final += mundo          # Brasil por data; mundo por relevância
    for it in final:
        it.pop("_d", None)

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
