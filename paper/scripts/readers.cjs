/* Two offline readers. All prose, links, captions and math come from the
   committed Markdown. KaTeX runs at build time. The reader itself needs
   neither JavaScript nor a network connection. */
"use strict";
const fs = require("node:fs");
const {createHash} = require("node:crypto");
const path = require("node:path");
const assert = require("node:assert/strict");
const katex = require("katex");
const md = require("markdown-it")({html: true, linkify: false, typographer: false});
const root = path.resolve(__dirname, "..");
const read = file => fs.readFileSync(path.join(root, file), "utf8");
const esc = md.utils.escapeHtml;
const write = process.argv.includes("--write");

function convert(lang) {
  const ja = lang === "ja";
  const pick = (j, e) => ja ? j : e;
  const other = pick("en","ja");
  const source = read("report-" + lang + ".md");
  const title = source.match(/^# (.+)$/m)[1];
  const math = [];
  // Protect math before the Markdown parser encounters pipes, numbered
  // lists, typographic underscores or the end of an aligned row.
  const plain = source.replace(/\$\$\n([^$]+?)\n\$\$|\$([^$\n]+)\$/g, (_, block, inline) => {
    const expression = block ?? inline;
    const markup = katex.renderToString(expression, {
      output: "mathml", displayMode: !!block, throwOnError: true, trust: false, strict: "ignore"
    });
    assert(!markup.includes("katex-error"));
    const number = math.push(markup) - 1;
    return block ? "\n\n<div class=\"equation\">FORMULA" + number + "END</div>\n\n" : "FORMULA" + number + "END";
  });
  assert(!plain.includes("$"), "Unmatched math delimiter");
  const places = Array.from(source.matchAll(/<a name="([^"]+)"><\/a>/g), r=>r[1]);
  const entries = Array.from(source.matchAll(/^- \[(.+?)\]\(#([^)]+)\)$/gm));
  assert(entries.length >= 10);
  const nav = entries.map(([, name, id]) => '<li><a href="#' + id + '">' + esc(name) + '</a></li>').join("\n");
  const figures = JSON.parse(read("assets/figures.json"))[lang].figures;
  // The local readers can open the corresponding experiment directly.
  // Use figure keys because the numbering differs between editions.
  const labs = {
    adoption:   ["survey","same",pick("署名者と受信方針を入れ替える","Move a signer or change a receiver’s policy")],
    known:      ["survey","known",pick("署名者の追加数を変えて比較する","Vary the number of extra signers")],
    shares:     ["survey","shares",pick("1,000 ASで配置割合の目標を変える","Set a target share across 1,000 ASes")],
    capacity:   ["explorer","overlap",pick("広告の長さを変えて境界を確かめる","Find the byte limit for paired blocks")],
    deadlines:  ["explorer","star",pick("作業枠と遅延を変えてみる","Change the capacity or delay bound")],
    forest:     ["inspect","forest",pick("12拠点の日程を検査する","Inspect the twelve-site schedule")],
    contention: ["inspect","contention",pick("同じ作業枠を使う5拠点を調べる","Inspect the shared slots at five sites")],
    barriers:   ["inspect","barriers",pick("8拠点の日程を動かしてみる","Try an earlier finish at eight sites")],
    provision:  ["explorer","provision",pick("併記する送信者を選び直す","Change which senders can pair the blocks")],
    probability:["probability","probability",pick("署名を始める順序と同時停止の確率を変える","Vary the order and joint outage probability")],
    scale:      ["scale","scale",pick("2群の分け方と必要な追加数を比べる","Compare the order and quotas of two groups")],
    services:   ["services","services",pick("何件のサービスを同時に維持できるか試す","Vary how many services must succeed together")],
    response:   ["dependence","dependence",pick("入力の重なりを変えて6通りの判定を比べる","Change input overlap for six protocol checks")],
    shared:     ["shared","shared",pick("同じ設定や上流ASを共有する効果を試す","Compare shared and separately drawn inputs")]
  };
  let body = md.render(plain);
  body = body
    .replace(/<p><a name="([^"]+)"><\/a><\/p>/g, '<div class="anchor" id="$1"></div>')
    .replace(/<a name="([^"]+)"><\/a>/g, '<div class="anchor" id="$1"></div>')
    .replace(/<p><img (.+?)><\/p>\s*<p><strong>(Figure [0-9]+\.|図[0-9]+)<\/strong>(.+?)<\/p>/g,
      '<figure><img loading="lazy" $1><figcaption><strong>$2</strong>$3</figcaption></figure>')
    .replace(/<img loading="lazy" src="assets\/(?:en|ja)\/([a-z]+)\.png"/g, (start, key) => {
      const f=figures[key];
      return start+' width="'+f.width+'" height="'+f.height+'"';
    })
    .replace(/<div class="equation">/g, '<div class="equation" tabindex="0" role="group" aria-label="'+pick("数式","Equation")+'">')
    .replace(/<table>/g, '<div class="scroll" tabindex="0" role="region" aria-label="'+pick("表","Table")+'"><table>')
    .replace(/<\/table>/g, '</table></div>')
    .replace(/<h2>(Contents|目次)<\/h2>\s*<ul>[\s\S]*?<\/ul>/, "")
    .replace('href="report-'+other+'.md"', 'href="read-'+other+'.html"')
    .replace('href="README.md#try"', 'href="index.html?lang='+lang+'#try"')
    .replace(/(<figure><img [^>]*src="assets\/(?:en|ja)\/([a-z]+)\.png"[\s\S]*?<\/figcaption>)<\/figure>/g,
      (all, figure, key) => {
        if (!Object.hasOwn(labs,key)) return all;
        const [app, preset, label] = labs[key];
        const href = app+".html?case="+preset+"&amp;lang="+lang;
        return figure+'<a class="experiment" href="'+href+'">'+esc(label)+' <span aria-hidden="true">→</span></a></figure>';
      })
    .replace(/<figure>(<img [^>]*src="(assets\/(?:en|ja)\/[a-z]+\.png)"[^>]*>)/g, (_, img, src) =>
      '<figure><a class="zoom" href="'+src+'" title="'+pick("図を拡大","View at full size")+'">'+img+'</a>')
    .replace(/FORMULA([0-9]+)END/g, (_, n) => math[+n]);
  assert.equal((body.match(/class="experiment"/g)||[]).length, Object.keys(labs).length);
  assert(!body.includes("FORMULA"));
  for (const id of places) assert(body.includes('id="'+id+'"'), id);
  assert.equal((body.match(/<math /g)||[]).length, math.length);
  assert.equal((body.match(/<figure>/g)||[]).length, (source.match(/^!\[/gm)||[]).length);
  assert.equal((body.match(/<table>/g)||[]).length, (source.match(/^\| ---/gm)||[]).length);
  // Native MathML, external links on explicit navigation only.
  const out = [
    '<!doctype html><html lang="'+lang+'"><head><meta charset="utf-8">',
    '<meta name="viewport" content="width=device-width,initial-scale=1">',
    '<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; img-src \'self\' file:; style-src \'unsafe-inline\'; base-uri \'none\'; form-action \'none\'">',
    '<title>'+esc(title)+' · PQC Network Proofs</title>',
    '<style>',read("scripts/reader.css").trim(),'</style></head><body>',
    '<a class="skip" href="#article">'+pick("本文へ","Skip to paper")+'</a>',
    '<header><div><a class="brand" href="index.html?lang='+lang+'">PQC Network Proofs</a>',
    '<nav aria-label="'+pick("形式とツール","Formats and tools")+'">',
    '<a href="read-'+other+'.html" hreflang="'+other+'">'+pick("English","日本語")+'</a>',
    '<a href="report-'+lang+'.md">Markdown</a>',
    '<a href="../output/pdf/pqc-network-proofs-'+lang+'.pdf">PDF</a>',
    '<a href="index.html?lang='+lang+'#try">'+pick("計算例","Explore")+'</a></nav></div></header>',
    '<main><aside><nav aria-label="'+pick("目次","Contents")+'">',
    '<a class="return" href="#top">'+pick("先頭へ戻る","Back to top")+'</a>',
    '<ul>',nav,'</ul></nav></aside>',
    '<article id="article"><div id="top" class="anchor"></div>',
    '<details class="mobile"><summary>'+pick("目次を開く","Table of contents")+'</summary><ul>'+nav+'</ul></details>',
    '<p class="scrollhint">'+pick("図をタップすると拡大できます。長い数式と表は左右にスクロールできます。","Tap a figure to enlarge it. Scroll wide equations and tables sideways.")+'</p>',
    body.trim().replace('<div class="anchor" id="top"></div>', ''),'</article></main><a class="jump" href="#top">'+pick("目次 ↑","Top ↑")+'</a></body></html>',''
  ].join("\n");
  const file="read-"+lang+".html";
  if (write) fs.writeFileSync(path.join(root,file), out, "utf8");
  assert.equal(read(file)===out,true, file+" is stale. Run npm --prefix paper run readers");
  console.log(file+" · "+math.length+" formulas · "+places.length+" anchors · "+entries.length+" contents links");
}
for (const lang of ["en","ja"]) convert(lang);

const inputs = ["report-en.md", "report-ja.md", "read-en.html", "read-ja.html",
                "scripts/readers.cjs", "scripts/reader.css", "package-lock.json"];
const manifest = JSON.stringify(Object.fromEntries(inputs.map(name =>
  [name, createHash("sha256").update(read(name)).digest("hex")])), null, 2)+"\n";
const record="assets/readers.json";
if(write) fs.writeFileSync(path.join(root,record),manifest);
assert.equal(read(record),manifest,"Refresh the reader manifest with npm run readers");
