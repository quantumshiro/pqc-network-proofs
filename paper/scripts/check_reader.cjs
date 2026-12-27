/* Browser regression tests for the two HTML articles and the offline portal.
   Run npm ci --prefix paper --ignore-scripts first; set CHROME_BIN if needed.
   Optional argument: root of an extracted reading bundle, source bundle or checkout. */
"use strict";
const assert=require("node:assert/strict");
const path=require("node:path");
const fs=require("node:fs");
const {pathToFileURL}=require("node:url");
const {chromium}=require("playwright-core");
const root=process.argv[2]?path.resolve(process.argv[2]):path.resolve(__dirname,"..","..");
const paper=path.join(root,"paper");
const entry=fs.existsSync(path.join(root,"index.html"))?"../index.html":"index.html";
const url=name=>pathToFileURL(path.join(paper,name)).href;

async function test() {
  const browser=await chromium.launch(process.env.CHROME_BIN?
    {executablePath:process.env.CHROME_BIN}:{channel:"chrome"});
  try {
    const page=await browser.newPage();
    const issues=[];
    page.on("pageerror",e=>issues.push(e.message));
    page.on("console",m=>{if(m.type()==="error")issues.push(m.text())});
    await page.route(/^https?:/,route=>{issues.push("Unexpected network request");return route.abort()});
    const widths=[320,375,414,768,900,901,1080,1440];
    async function layout(width,lang){
      await page.setViewportSize({width,height:800});
      const info=await page.evaluate(async()=>{
        await document.fonts.ready;
        const bad=[...document.querySelectorAll("article p, article h2, article h3")]
          .filter(e=>e.scrollWidth>e.clientWidth+2&&!e.closest(".equation,.scroll"))
          .map(e=>e.innerText.slice(0,60));
        return [document.documentElement.scrollWidth,innerWidth,document.documentElement.lang,bad];
      });
      assert.equal(info[0],info[1],lang+" horizontal overflow at "+width);
      assert.equal(info[2],lang);
      assert.deepEqual(info[3],[],lang+" clipped paragraph at "+width+" ("+info[3]+")");
    }
    for(const lang of ["ja","en"]){
      await page.goto(url(entry)+"?lang="+lang);
      for(const w of widths)await layout(w,lang);
      await page.locator("#switch").click();
      const other=lang==="en"?"ja":"en";
      assert.equal(await page.getAttribute("html","lang"),other);
      assert.equal(await page.locator("#review").evaluate(a=>a.href),url("review-"+other+".md"));
      await page.locator('[href*="survey.html?case=known"]').click();
      assert.equal(await page.getAttribute("html","lang"),other);
      assert.deepEqual(await page.evaluate(()=>reports.map(r=>r.out.completions.passing)),["5","3"]);
      await page.goBack();
      assert.equal(await page.getAttribute("html","lang"),other);
      await page.locator("#switch").click();
      await page.locator('.edition[lang="'+lang+'"] .main').click();
      assert.equal(page.url(),url("read-"+lang+".html"));
      const source=fs.readFileSync(path.join(paper,"report-"+lang+".md"),"utf8");
      const actual=await page.evaluate(async()=>{
        const figures=[...document.images];
        await Promise.all(figures.map(img=>{img.loading="eager";return img.decode()}));
        const formulas=[...document.querySelectorAll("math")];
        const ids=[...document.querySelectorAll("[id]")].map(e=>e.id);
        const problems=[...document.querySelectorAll('a[href^="#"]')].filter(
          a=>!document.getElementById(a.hash.slice(1))).map(a=>a.hash);
        return {figures:figures.length,tables:document.querySelectorAll('table').length,
          math:formulas.length,duplicates:ids.length-new Set(ids).size,broken:problems,
          mathProblems:formulas.filter(m=>!m.getBoundingClientRect().height||m.querySelector("merror")).length,
          badImages:figures.filter(img=>!img.alt||!img.complete||img.closest("a.zoom")?.href!==img.src||
            img.naturalWidth!==+img.getAttribute("width")||
            img.naturalHeight!==+img.getAttribute("height")).length};
      });
      assert.deepEqual(actual,{
        figures:(source.match(/^!\[/gm)||[]).length,tables:(source.match(/^\| ---/gm)||[]).length,
        math:(source.match(/\$\$\n[^$]+?\n\$\$|\$[^$\n]+\$/g)||[]).length,
        duplicates:0,broken:[],mathProblems:0,badImages:0
      });
      for(const w of widths)await layout(w,lang);
      await page.locator('aside a[href="#sec-provision"]').click();
      assert(await page.evaluate(()=>document.getElementById("sec-provision").getBoundingClientRect().top<70));
      await page.setViewportSize({width:360,height:810});
      await page.locator(".mobile summary").click();
      await page.locator('.mobile a[href="#sec-bridge"]').click();
      assert(await page.evaluate(()=>document.getElementById("sec-bridge").getBoundingClientRect().top<70));
      await page.emulateMedia({colorScheme:"dark"});
      await layout(360,lang);
      await page.emulateMedia({colorScheme:"light"});
      await page.locator("#fig-known + figure .zoom").click();
      assert.equal(page.url(),url("assets/"+lang+"/known.png"));
      assert(await page.locator("img").evaluate(img=>img.naturalWidth>1000));
      await page.goBack();
      const figures=await page.locator(".experiment").evaluateAll(links=>links.map(a=>{
        const u=new URL(a.href);
        return [u.searchParams.get("case"),u.searchParams.get("lang")];
      }));
      const cases=["same","known","overlap","star","forest","contention","barriers","provision"];
      assert.deepEqual(figures,cases.map(name=>[name,lang]));
      for(const name of cases){
        await page.locator('.experiment[href*="case='+name+'&"]').click();
        assert.equal(await page.getAttribute("html","lang"),lang);
        const check=await page.evaluate(()=>{
          if(typeof reports!=="undefined")return origin;
          if(typeof active!=="undefined")return active;
          return nameOfCase;
        });
        assert.equal(check,name);
        await page.goBack();
      }
      await page.locator("header a[href$='#try']").click();
      assert.equal(new URL(page.url()).hash,"#try");
      assert.equal(await page.getAttribute("html","lang"),lang);
      await page.goBack();
      await page.locator(".brand").click();
      await page.locator('[href^="survey.html?case=large"]').click();
      assert.equal(await page.getAttribute("html","lang"),lang);
      assert.deepEqual(await page.evaluate(()=>reports.map(r=>r.out.served.length)),[2,1,1]);
      await page.goBack();
      await page.locator('[href^="inspect.html?case=line"]').click();
      assert.equal(await page.getAttribute("html","lang"),lang);
      assert.deepEqual(await page.evaluate(()=>[result.lower,result.finish,plan.sites.length]),[4999,4999,5000]);
      await page.goBack();
      await page.locator('[href^="explorer.html?case=provision"]').click();
      assert.equal(await page.getAttribute("html","lang"),lang);
      assert.deepEqual(await page.evaluate(()=>selected?.current?.times),[2,0,1,3]);
      console.log(lang,actual.figures+" figures,",actual.tables+" tables,",actual.math+" formulas,",
        widths.length+" widths. Contents, examples, images and anchors passed.");
    }
    for(const lab of ["adoption","waves","algorithms"]){
      await page.goto(url("../docs/"+lab+"-lab.html"));
      assert(await page.locator("h1").first().isVisible(),lab);
    }
    assert.deepEqual(issues,[]);
    console.log("Offline navigation passed with no external requests.");
  } finally {
    await browser.close();
  }
}
test().catch(e=>{console.error(e);process.exitCode=1});
