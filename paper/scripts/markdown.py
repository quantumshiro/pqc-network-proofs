#!/usr/bin/env python3
"""Build two complete Markdown editions from the manuscript sources and LaTeX labels.

Only the small, explicit set of environments in this paper is accepted. Untranslated
macros, labels, figures, citations, or table cells are errors, not silent omissions.
Run after latexmk. Requires only the Python standard library.
"""
import argparse
from pathlib import Path
import re
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
LEAN_SOURCES = tuple('paper/' + p.name for p in sorted(ROOT.glob('*.lean')))
ALT = {
    "ja": {
        "shared": "DNSSECで1件の配送率は40%。10件すべてに届く確率はゾーンの状態を毎回選ぶと約0.0105%、共有してTCP上限だけを独立に選ぶと約20%。",
        "scale": "各群151 AS、追加順と停止が独立。交互導入で99.75%に必要な追加数は、一方でよい場合は群間独立で154、依存が不明なら229。両方が必要なら順に263、266。",
        "services": "各サービスの成立率を99.99%に保つ。独立なら全件が同時に成立する確率は1,000件で90.483289%、10,000件で36.786105%。依存が不明な場合の下限は順に90%、0%。",
        "response": "2条件の割合を80%と75%に固定したときの成立率の範囲。DNSSECは25〜45%、TLSは55〜95%、QUICとSSHの予備は55〜75%、IKEv2は80〜100%、SSHの通常時は100%。",
        "probability": "追加順と停止が独立でAS間の停止も独立なら、99.75%に必要なのは重み付きで1 AS、一様で2 AS。追加順と停止の関係が不明なら保証には3 ASが必要。AS 1と4が必ず同時に止まると未達。",
        "transition": "旧・旧から新・新へ。片側を先に替えると併記を要する二つの混在状態のどちらかを通る。",
        "provenance": "起点から中継、受信者への広告と、各署名が対象とする宛先ASおよび経路の対応。",
        "adoption": "実装4、使用3、必須1の5 AS。署名者を経路外へ移すと可用性が、必須受信者を移すと由来の保証が失われ得る。",
        "shares": "302 ASからの追加。95%の配置で停止に耐えるには、1か600の一方でよいなら235 AS、1が必要なら287 AS、両方なら295 AS。全配置での保証には順に301、302、302 AS。",
        "known": "追加数0から4に対し、全体は順に1、4、6、4、1通り。任意の1台の停止に耐えるのは、確認済みが1と4なら0、2、5、4、1通り、2と4なら0、1、3、3、1通り。",
        "components": "A・B・Cをまとめて切り替え、D、Eの順に切り替える。最大の強連結成分は3拠点。",
        "timing": "時刻6から11までの6回の送信は、受信者の切替と配送の時刻によって新旧どちらの設定にも届き得る。",
        "capacity": "追加分1,656 Bまでは個別に切替可能。1,657から2,411 Bでは全3拠点の一括反映が必要。以後は移行先も上限超過。",
        "provision": "AとB、AとCに両向きの広告がある。Aだけが併記できれば移行可能で、Bだけでは不可能。A、B、Cで併記できれば任意の1拠点の併記機能喪失に備えられる。",
        "barriers": "送信側A・B・Cの3組の対がU・V・Wへ送り、DはXへ送る。上段ではCからVへの配送が間に合わず、最短の下段は時刻4で完了する。",
        "forest": "3組の送信側は時刻0から8、受信側は11、14、17で切り替わる。下限の13より4刻み遅い。",
        "contention": "AがBへ、CとDがEへ送る。時刻0にAとC、1にD、2にB、3にEを切り替える日程が最短。",
        "policy": "3拠点の直線で双方向の依存を片方向にすると1拠点ずつ切り替えられる。末端から起点への広告を加えると閉路になる。",
        "common": "3拠点で別々のML-DSAを欠く配置と、ML-DSA-44とSLH-DSA-SHA2-128sを全員が共有する配置の比較。",
        "overlap": "三つのML-DSAと二つのSLH-DSAを結ぶ6組の停止。両系統にまたがる三つを共有すれば一つ以上残る。",
        "deadlines": "A、B、CがDへ送信する。最大遅延2で同時切替上限が3、2、1の場合、最終切替の最小時刻はそれぞれ2、3、4。",
        "quic": "ClientHelloが1,506、2,422、2,572、2,573 Bのとき、受信量は順に2,550、2,550、2,700、3,900 B。",
    },
    "en": {
        "shared": "Each DNSKEY reply fits with probability 40%. All ten fit with probability about 0.0105% for separate zone draws or about 20% with a common state and independent TCP caps.",
        "scale": "With 151 ASes per group and outages independent of rollout, alternation needs 154 additions if either signer suffices, or 229 with unknown group dependence. Requiring both gives 263 and 266.",
        "services": "Each service has availability 99.99%. With independence, the chance that all work falls from 90.483289% at 1,000 to 36.786105% at 10,000. With unspecified dependence the lower bounds are 90% and zero.",
        "response": "At input rates of 80% and 75%, the six ranges are 25–45% for DNSSEC, 55–95% for TLS, 55–75% for QUIC, 80–100% for IKEv2, 100% for SSH selection and 55–75% for SSH reserve.",
        "probability": "With independent AS losses and order independent of losses, 99.75% takes one weighted or two uniform additions. Guaranteeing that target under any coupling takes three. With simultaneous losses the target is infeasible.",
        "provenance": "The origin signs for the transit AS. The transit AS signs the extended path for the receiver.",
        "barriers": "Three distinct pairs of A, B and C feed U, V and W. D feeds X. The upper row violates the gap from C to V. The lower row finishes optimally at four.",
        "forest": "Three sender groups change at indices zero through eight. The receivers follow at 11, 14 and 17. The bound of 13 falls four ticks short.",
        "contention": "A feeds B. C and D feed E. An optimal schedule changes A and C at zero, D at one, B at two and E at three.",
        "adoption": "Four of five ASes have PQ support. Moving the signer or the enforcing receiver off the demand changes coverage without changing any rate.",
        "shares": "Out of 302 possible new signers, the 95% target requires 235 additions if either AS 1 or 600 suffices, 287 if AS 1 is required, and 295 if both are required. Universal coverage requires 301, 302 and 302.",
        "known": "For zero through four additions the totals are 1, 4, 6, 4 and 1. The counts surviving any one loss are 0, 2, 5, 4 and 1 with signers 1 and 4, and 0, 1, 3, 3 and 1 with 2 and 4.",
        "components": "A, B and C change together, followed by D and then E. The largest strongly connected component has three sites.",
        "capacity": "One at a time through 1,656 extra bytes, all three together through 2,411, then the new advertisement exceeds the limit.",
        "provision": "A shares a two-way feed with B and another with C. Pairing at A suffices, pairing at B alone fails, and pairing at A, B and C tolerates one loss.",
        "policy": "Bidirectional dependencies become one-way dependencies on a three-site line. Adding a return feed closes the cycle.",
        "overlap": "Three ML-DSA profiles and two SLH-DSA profiles form six pairs. Provisioning 44, 65 and SHA2-128s leaves a survivor in all eight events.",
        "deadlines": "A, B and C send to D. With a delay bound of two, capacities three, two and one give last switch indices two, three and four.",
        "quic": "ClientHello sizes of 1,506, 2,422, 2,572 and 2,573 bytes yield received totals of 2,550, 2,550, 2,700 and 3,900 bytes.",
    },
}


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def fail_if(condition, message):
    if condition:
        raise ValueError(message)


def extract(source, command):
    return re.search(r"\\newcommand\{\\" + command + r"\}\{(.*?)\}\s*$", source, re.M)[1]


def identifier(key):
    return key.replace(":", "-")


def anchor(key):
    return f'<a name="{identifier(key)}"></a>'


def argument(source, start):
    """Read a braced command argument, allowing nested TeX groups."""
    fail_if(source[start] != "{", source[start:start+40])
    depth = 0
    for i in range(start, len(source)):
        if source[i] in "{}" and source[i-1:i] != "\\":
            depth += 1 if source[i] == "{" else -1
            if not depth:
                return source[start+1:i], i+1
    raise ValueError(f"Unclosed argument at {source[start:start+60]}")


def replace_macro(text, name, transform):
    prefix = "\\" + name + "{"
    while prefix in text:
        pos = text.index(prefix)
        value, end = argument(text, pos + len(prefix) - 1)
        text = text[:pos] + transform(value) + text[end:]
    return text


def math(source):
    text = re.sub(r"\\card\s+([A-Za-z])", r"\\card{\1}", source.strip())
    text = replace_macro(text, "card", lambda v: r"\lvert " + v + r"\rvert")
    text = text.replace(r"\{", r"\lbrace ").replace(r"\}", r"\rbrace ")
    # Prevent Markdown parsers from interpreting a comparison as an HTML tag.
    text = text.replace("<", r"\lt ").replace(">", r"\gt ")
    fail_if(r"\card" in text or "$" in text, text)
    # GitHub decodes punctuation escapes before rendering math. It keeps
    # TeX's row delimiter if it occurs at the end of a source line.
    text = text.replace(r"\!", "").replace(r"\,", " ")
    text = re.sub(r"[ \t]*\n\s*", " ", text.strip())
    return re.sub(r"\\\\(?:\[\d+pt\])?\s*", lambda _: "\\\\\n", text)


def bibliography():
    entries = {}
    for match in re.finditer(r"^@\w+\{([^,]+),\n(.*?)\n\}", read("references.bib"), re.M | re.S):
        key, item = match.groups()
        fields = {}
        for field in re.finditer(r"(?:^|,\s*)(\w+)=\{", item.strip()):
            value, _ = argument(item.strip(), field.end() - 1)
            value = re.sub(r"\\texttt\{([^}]+)\}", r"`\1`", value)
            fields[field[1]] = value.replace("{", "").replace("}", "").replace("--", "–")
        authors = fields.get("author", "")
        if "editor" in fields:
            authors += (", " if authors else "") + fields["editor"] + (
                " (eds.)" if " and " in fields["editor"] else " (ed.)")
        authors = authors.replace("Van Geest, D.", "D. Van Geest")
        authors = re.sub(r" and (?=.* and )", ", ", authors)
        venue = fields.get("booktitle", fields.get("howpublished", ""))
        if not venue and "publisher" in fields:
            venue = fields["publisher"]
            if fields.get("edition") == "2":
                venue += ", 2nd ed."
        if "journaltitle" in fields:
            venue = f'{fields["journaltitle"]} {fields["volume"]}'
            if "number" in fields:
                venue += f'({fields["number"]})'
            if "eid" in fields:
                venue += ", article " + fields["eid"]
        if "type" in fields:
            venue = fields["type"] + " " + fields["number"]
        source = ", ".join(x for x in (venue, fields.get("year", fields.get("date")),
                                      fields.get("pages"), fields.get("note")) if x)
        doi = fields.get("doi")
        url = fields.get("url") or ("https://doi.org/" + quote(doi, safe="/.:_-"))
        title = fields["title"]
        entry = f"{authors.rstrip('.')}. [{title}]({url}). {source}."
        if doi:
            entry += f" [DOI {doi}](https://doi.org/{quote(doi, safe='/.:_-')})"
        fail_if(key in entries or not authors or not source, f"Invalid bibliography for {key}")
        entries[key] = entry
    return entries


class Edition:
    def __init__(self, lang):
        self.lang = lang
        self.en = lang == "en"
        self.doc = ROOT / f"report-{lang}.md"
        source = read("english.tex" if self.en else "main.tex")
        parts = re.findall(r"\\input\{((?:en/)?sections/[^}]+)\}", source)
        self.tex = "\n\n".join(read(p + ".tex") for p in parts)
        base = f"build/pqc-network-proofs-{lang}"
        self.labels = dict(re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}", read(base + ".aux"), re.M))
        order = re.findall(r"^\s*\\entry\{([^}]+)\}", read(base + ".bbl"), re.M)
        self.ids = {key: i for i, key in enumerate(order, 1)}
        self.metadata = read("metadata.tex") + "\n" + read("en/preamble.tex")
        self.project = extract(self.metadata, "ProjectURL")
        self.rev = extract(self.metadata, "Revision")
        self.toc = []
        self.figures = set()
        self.cited = set()
        self.sub = 0
        self.sec = ""

    def choose(self, en, ja):
        return en if self.en else ja

    def cite(self, match):
        pin, raw = match.groups()
        keys = [key.strip() for key in raw.split(",")]
        self.cited.update(keys)
        labels = sorted(self.ids[key] for key in keys)
        refs = ", ".join(f"[{n}](#ref-{n})" for n in labels)
        return "[" + refs + (", " + pin if pin else "") + "]"

    def link(self, match):
        cmd, key = match.groups()
        n = self.labels[key]
        words = {"eqref": f"({n})", "eqjp": self.choose(f"Equation ({n})", f"式({n})"),
                 "figref": self.choose(f"Figure {n}", f"図{n}"),
                 "tabref": self.choose(f"Table {n}", f"表{n}"), "ref": n}
        return f"[{words[cmd]}](#{identifier(key)})"

    def src(self, match):
        path, name, line = match.groups()
        url = f"{self.project}/blob/{self.rev}/NetworkPQC/{path}.lean#L{line}"
        return f"[`{name}`]({url})"

    def inline(self, raw):
        values = []

        def store_math(match):
            # In e.g. \overline{S}_i=\sum_{j...}, GitHub otherwise pairs
            # the underscores as emphasis. TeX ignores a space after \sum.
            values.append(math(match[1]).replace(r"\sum_", r"\sum _"))
            return f"@MATH{len(values)-1}@"

        t = re.sub(r"\$([^$]+)\$", store_math, raw.strip())
        t = t.replace(r"\%", "%").replace(r"\_", "_").replace(r"\ ", " ")
        t = t.replace(r"\ProjectURL", self.project).replace(r"\Revision", self.rev)
        for field in ("AuthorDisclosure", "EnglishDisclosure"):
            t = t.replace("\\" + field, extract(self.metadata, field))
        t = t.replace(r"\noindent", "").replace("~", " ").replace("--", "–")
        t = re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}", self.cite, t)
        t = re.sub(r"\\(ref|eqjp|eqref|figref|tabref)\{([^}]+)\}", self.link, t)
        t = re.sub(r"\\src\{([^}]+)\}\{([^}]+)\}\{(\d+)\}", self.src, t)
        t = replace_macro(t, "bsize", lambda v: v.replace("{,}", ",") + " B")
        t = replace_macro(t, "term", lambda v: (f"**{v}**" if self.en else f"<strong>{v}</strong>"))
        for cmd in ("code", "texttt"):
            t = replace_macro(t, cmd, lambda v: "`" + v + "`")
        t = re.sub(r"\\href\{([^}]+)\}\{([^}]+)\}", r"[\2](\1)", t)
        t = re.sub(r"\b(Section|Theorem|Corollary) \[([0-9A-Z.]+)\]\(#(sec|thm)-",
                   r"[\1 \2](#\3-", t)
        t = re.sub(r"(定理|系)\[(\d+)\]\(#thm-", r"[\1\2](#thm-", t)
        t = re.sub(r"第\[([0-9.]+)\]\((#sec-[^)]+)\)(節|項)", r"[第\1\3](\2)", t)
        for name in LEAN_SOURCES:
            t = t.replace(f"`{name}`", f"[`{name}`]({name.removeprefix('paper/')})")
        for name in ("paper/data/provisioning.csv", "paper/data/rollouts.csv",
                     "paper/data/deadlines.csv", "paper/data/groups.json"):
            t = t.replace(f"`{name}`", f"[`{name}`]({name.removeprefix('paper/')})")
        for item in ("rollouts.csv", "deadlines.csv", "provisioning.csv", "lower-bounds.csv", "mixed-delays.csv", "shares.csv",
                     "probability.csv", "scale.csv", "responses.csv", "services.csv", "shared.csv"):
            t = t.replace(f"`{item}`", f"[`{item}`](data/{item})")
        fail_if("\\" in t or "$" in t or "{" in t or "}" in t, f"Untranslated TeX in {t[:300]}")
        # GitHub may leave inline math as literal text in a hyphenated word.
        # Flag the English phrasing so the author can move the variable.
        if self.en:
            fail_if(re.search(r"\w-@MATH\d+@", t), f"Hyphen before inline math in {raw[:180]}")
        else:
            # Separate inline math from Japanese punctuation.
            t = re.sub(r"(?<=\S)(?=@MATH\d+@)", " ", t)
        return re.sub(r"@MATH(\d+)@", lambda m: "$" + values[int(m[1])] + "$", t)

    def artwork(self, kind, block):
        caption, key = re.search(r"\\caption\{(.+)\}\\label\{([^}]+)\}", block).groups()
        caption, n = self.inline(caption), self.labels[key]
        lines = [anchor(key), ""]
        if kind == "figure":
            name = re.search(r"\\input\{(?:en/)?figures/([^}]+)\}", block)[1]
            self.figures.add(name)
            lines += [f"![{ALT[self.lang][name]}](assets/{self.lang}/{name}.png)", "",
                      self.choose(f"**Figure {n}.** {caption}", f"**図{n}**　{caption}")]
        else:
            lines.extend([self.choose(f"**Table {n}.** {caption}", f"**表{n}**　{caption}"), ""])
            data = re.search(r"\\begin\{tabular\*\}[^\n]*\n(.*?)\\end\{tabular\*\}", block, re.S)[1]
            rows = []
            for row in data.splitlines():
                if row.strip() in (r"\toprule", r"\midrule", r"\bottomrule", "") or row.startswith(r"\addlinespace"):
                    continue
                fail_if(not row.endswith(r"\\") or "&" not in row, row)
                cells = [self.inline(c) for c in row[:-2].split("&")]
                fail_if(rows and len(cells) != len(rows[0]), row)
                fail_if(any("|" in c for c in cells), row)
                rows.append(cells)
            align = ["---"] * len(rows[0])
            for i in range(1, len(align)):
                if all(re.match(r"^[0-9,]+(?: ?/ ?[0-9,]+)?$", row[i]) for row in rows[1:]):
                    align[i] = "---:"
            rows.insert(1, align)
            lines += ["| " + " | ".join(row) + " |" for row in rows]
            note = re.search(r"\\tabnote\{(.+)\}", block)
            if note:
                lines.extend(["", self.inline(note[1])])
        return "\n".join(lines)

    def section(self, sub, title, key):
        heading = self.inline(title)
        if sub:
            self.sub += 1
            n = f"{self.sec.removeprefix('付録')}.{self.sub}"
            if key:
                fail_if(self.labels[key] != n, f"{key} number differs from PDF ({n}, {self.labels[key]})")
            key = key or "sub-" + n.replace(".", "-").lower()
            return f"{anchor(key)}\n\n### {n} {heading}"
        self.sec = self.labels[key]
        self.sub = 0
        n = "Appendix " + self.sec if self.en and self.sec.isalpha() else self.sec
        self.toc.append(f"- [{n} {heading}](#{identifier(key)})")
        return f"{anchor(key)}\n\n## {n} {heading}"

    def block(self, mode, content):
        if mode in ("figure", "table"):
            return self.artwork(mode, content)
        if mode == "verbatim":
            return "```sh\n" + content.strip() + "\n```"
        if mode == "enumerate":
            return "\n".join(f"{i}. {self.inline(v)}" for i, v in
                             enumerate(content.strip().split(r"\item ")[1:], 1))
        if mode == "display":
            return "$$\n" + math(content) + "\n$$"
        key = re.search(r"\\label\{([^}]+)\}", content)[1]
        expr = math(content.replace(r"\label{" + key + "}", ""))
        return f"{anchor(key)}\n\n$$\n{expr}" + r"\tag{" + self.labels[key] + "}\n$$"

    def paragraphs(self, lines):
        out = []
        paragraph = []

        def flush():
            if paragraph:
                join = " " if self.en else ""
                out.append(self.inline(join.join(paragraph)))
                paragraph.clear()

        i = 0
        while i < len(lines):
            line = lines[i].strip()
            i += 1
            if line in ("", r"\clearpage", r"\smallskip", r"\par", r"\begingroup\small",
                        r"\endgroup", r"\noindent", r"\end{result}", r"\end{corollary}", r"\end{argument}"):
                flush()
                continue
            if line.startswith(r"\notepara{") or line == r"\begin{argument}":
                flush()
                title = self.choose("Proof sketch", "証明の概略") if line == r"\begin{argument}" else line[10:-1]
                out.append("**" + title + "**")
                continue
            env = re.fullmatch(r"\\begin\{(result|corollary)\}\[(.+?)\]\\label\{([^}]+)\}", line)
            if env:
                flush()
                cmd, title, key = env.groups()
                n = self.labels[key]
                name = self.choose("Theorem ", "定理") if cmd == "result" else self.choose("Corollary ", "系")
                sep = ". " if self.en else "　"
                out.append(f"{anchor(key)}\n\n**{name}{n}{sep}{self.inline(title)}**")
                continue
            heading = re.fullmatch(r"\\(sub)?section\{(.+?)\}(?:\\label\{([^}]+)\})?", line)
            if heading:
                flush()
                sub, title, key = heading.groups()
                if not key and i < len(lines) and lines[i].startswith(r"\label{"):
                    key = lines[i][7:-1]
                    i += 1
                out.append(self.section(sub, title, key))
                continue
            env = re.match(r"\\begin\{(equation|figure|table|enumerate|verbatim)\}(?:\[htbp\])?(.*)", line)
            if env or line == r"\[":
                flush()
                mode, start = env.groups() if env else ("display", "")
                end = r"\end{" + mode + "}" if env else r"\]"
                scan = lines.index(end, i)
                block = "\n".join([start] + lines[i:scan])
                out.append(self.block(mode, block))
                i = scan + 1
                continue
            paragraph.append(line)
        flush()
        return out

    def edition(self):
        intro, text = self.tex.split(r"\section{", 1)
        paragraphs = self.paragraphs((r"\section{" + text).splitlines())
        names = self.choose(("arttitle", "artsubtitle", "EnglishDate"),
                            ("TitleJP", "SubtitleJP", "ReportDate"))
        title, subtitle, date = [extract(self.metadata, name) for name in names]
        author, institute = [extract(self.metadata, name) for name in ("AuthorName", "Affiliation")]
        head = [anchor("top"), "# " + title, "**" + subtitle + "**"]
        if author:
            head.append(" · ".join(v for v in (author, institute) if v))
        head.append(date + self.choose(
            " · [日本語版](report-ja.md) · [PDF](../output/pdf/pqc-network-proofs-en.pdf) · [Explore the examples](README.md#try) · [Data](data/README.md) · [Reproduction](README.md#reproduce)",
            " · [English paper](report-en.md) · [PDF](../output/pdf/pqc-network-proofs-ja.pdf) · [例を試す](README.md#try) · [データ](data/README.md) · [再現手順](README.md#reproduce)"))
        abstracts = re.findall(r"\\noindent\{\\heading (要旨|Abstract)\}\\quad\s*(.*?)\\par", intro, re.S)
        terms = re.findall(r"\\noindent\{(?:\\entry\{|\\heading )(キーワード|Keywords)\}+\s*\\quad\s*(.*?)\\par", intro)
        fail_if(len(abstracts) != len(terms) or len(terms) != (1 if self.en else 2), "Front matter changed")
        for (label, abstract), (keyword, tags) in zip(abstracts, terms):
            head.extend(["## " + label, self.inline(abstract.replace("\n", "")),
                         "**" + keyword + "**　" + self.inline(tags)])
        bib = bibliography()
        fail_if(set(self.ids) != set(bib) or self.cited != set(bib), "Incomplete bibliography")
        fail_if(set(ALT[self.lang]) != self.figures, "Check the figure descriptions")
        refs = self.choose("References", "参考文献")
        self.toc.append(f"- [{refs}](#references)")
        head.extend([self.choose("## Contents", "## 目次"), "\n".join(self.toc)])
        tail = [anchor("references"), "## " + refs]
        for k, n in self.ids.items():
            tail.append(f'{anchor("ref-" + str(n))}\n\n**[{n}]** {bib[k]}')
        tail.append(self.choose("[Back to top](#top)", "[先頭へ戻る](#top)"))
        md = "\n\n".join(head + paragraphs + tail) + "\n"
        keys = re.findall(r'<a name="([^"]+)"></a>', md)
        missing = {identifier(x) for x in self.labels} - set(keys)
        fail_if(missing or len(keys) != len(set(keys)), f"Missing or duplicate anchors {missing}")
        targets = set(re.findall(r"\]\(#([^)]+)\)", md))
        fail_if(targets - set(keys), f"Broken anchors {targets - set(keys)}")
        fail_if(md.count(r"\tag{") != self.tex.count(r"\begin{equation}"), "Missing equation")
        fail_if(md.count("#L") != self.tex.count(r"\src{"), "Missing Lean link")
        return md


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update both Markdown files")
    args = parser.parse_args()
    for lang in ("en", "ja"):
        ed = Edition(lang)
        text = ed.edition()
        if args.write:
            ed.doc.write_text(text, encoding="utf-8")
        fail_if(not ed.doc.exists() or text != read(ed.doc),
                f"{ed.doc.name} differs from source. Run make -C paper markdown")
        print(f"{ed.doc.name}: {len(ed.labels)} labels, {len(ed.cited)} references, "
              f"{len(ed.figures)} figures, {text.count('#L')} proof links.")


if __name__ == "__main__":
    main()
