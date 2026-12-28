/* Offline browser regression. The oracle raises the exact numerator and
   denominator in Node, never using the page's fixed-point enclosures.
   Check both the local route event and the integer service-count table. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {openBrowser}=require("./browser.cjs");
const paper=path.resolve(__dirname,"..");
const data=name=>fs.readFileSync(path.join(paper,"data",name),"utf8");

const demands=JSON.parse(data("shares.json"))[2].demands;
const active=[...new Set(demands.flatMap(d=>d.paths.flat()))].sort((a,b)=>a-b);
assert.deepEqual(active,[1,2,3,4,5,6,7,8,600]);
assert.equal(demands.length,2);
const pairs=[[2,3],[1,4],[600,3],[5,7],[6,8]];
const losses=[[],...active.map(a=>[a]),...pairs];
function network(lost){
  // The same local label in two distinct copies denotes two ASes.
  const routes=lost.flatMap((_,i)=>demands.map(d=>d.paths.map(p=>p.map(a=>i+"/"+a))));
  const unavailable=new Set(lost.flatMap((zs,i)=>zs.map(a=>i+"/"+a)));
  return routes.every(xs=>xs.some(p=>p.every(a=>!unavailable.has(a))));
}
const weights=losses.map(z=>z.length?1n:49986n);
const sum=xs=>xs.reduce((a,b)=>a+b,0n);
const good=sum(weights.filter((_,i)=>network([losses[i]])));
assert.equal(sum(weights),50000n);
assert.equal(good,49995n);
let total=0n;
for(const [i,a] of losses.entries())for(const [j,b] of losses.entries()){
  if(network([a,b]))total+=weights[i]*weights[j];
}
assert.equal(total,good*good);
for(const i of [0,1])for(const a of active){
  assert(pairs.some(pair=>{
    if(!pair.includes(a))return false;
    const before=[[],[]],after=[[],[]];
    before[i]=pair.filter(x=>x!==a);
    after[i]=pair;
    return network(before)&&!network(after);
  }));
}

const D=100000000n;
const defaultR=good*D/sum(weights);
const defaultG=99750000n;
const examples=[1,25,26,1000,10000,111111];
function parse(s){
  const [w,p=""]=String(s).split(".");
  return BigInt(w)*1000000n+BigInt(p.padEnd(6,"0"));
}
function showRate(k){
  const s=String(k).padStart(7,"0");
  return (s.slice(0,-6)+"."+s.slice(-6)).replace(/0+$/,"").replace(/\.$/,"");
}
function rounded(a,b,unit){
  const scaled=a*unit;
  return scaled/b+(2n*(scaled%b)>=b?1n:0n);
}
function format(a,b){
  const unit=10000000000n;
  if(a===0n)return "0%";
  if(a===b)return "100%";
  if(a*unit<b)return "<0.00000001%";
  if((b-a)*unit<b)return ">99.99999999%";
  const s=String(rounded(a,b,unit)).padStart(9,"0");
  const text=(s.slice(0,-8)+"."+s.slice(-8)).replace(/0+$/,"").replace(/\.$/,"");
  return (a*unit%b?"≈":"")+text+"%";
}
function gcd(a,b){return b?gcd(b,a%b):a}
function exact(r,g,d){
  const size=BigInt(d),k=gcd(r,D);
  const a=(r/k)**size,b=(D/k)**size;
  const failed=size*(D-r);
  const bounds=[D>failed?D-failed:0n,r];
  return {
    labels:[format(a,b),...bounds.map(m=>format(m,D))],
    hits:[a*D>=g*b,...bounds.map(m=>m>=g)],
    csv:[bounds[0],rounded(a,b,D),bounds[1]]
  };
}

// A second, exact check of a count above the interactive range. Bound
// -log(1-t) by its first 12 positive terms and the geometric tail.
function logBounds(rate){
  const t=D-rate,n=12n,factorial=479001600n;
  let first=0n;
  for(let i=1n;i<=n;i++)first+=(factorial/i)*t**i*D**(n-i);
  const factor=(n+1n)*rate;
  return {lo:first*factor,hi:first*factor+factorial*t**(n+1n),den:factorial*D**n*factor};
}
function largeMaximum(r,g){
  const a=logBounds(g),b=logBounds(r);
  const lo=a.lo*b.den/(b.hi*a.den),hi=a.hi*b.den/(b.lo*a.den);
  assert.equal(lo,hi);
  return lo;
}
function checkMaximum(r,g,product,robust){
  if(g===0n||r===D){
    assert.deepEqual([product,robust],["unlimited","unlimited"]);
    return;
  }
  const i=BigInt(product),j=BigInt(robust);
  if(i>111111n){
    assert.equal(i,largeMaximum(r,g));
  }else{
    assert(i===0n||exact(r,g,i).hits[0]);
    assert(!exact(r,g,i+1n).hits[0]);
  }
  assert(j*(D-r)<=D-g);
  assert((j+1n)*(D-r)>D-g);
}

const cases=[];
const csv=data("services.csv").trim().split(/\r?\n/);
assert.equal(csv.shift(),"services,signers,demands,lower_pct_1e6,product_pct_1e6,upper_pct_1e6,product_reaches,all_reach,allowed_failures_999,coverage_min_pct_1e6,coverage_max_pct_1e6");
for(const line of csv){
  const [d,signers,requirements,lower,product,upper,pass,all,allowed,smin,smax]=line.split(",").map(BigInt);
  assert.equal(signers,9n*d);
  assert.equal(requirements,2n*d);
  assert.equal(allowed,d/1000n);
  assert.equal(smin,rounded((allowed+1n)*10000n-d,(allowed+1n)*10000n,D));
  const top=d*9999n,den=(d-allowed)*10000n;
  assert.equal(smax,rounded(top>den?den:top,den,D));
  const ref=exact(defaultR,defaultG,d);
  assert.deepEqual(ref.csv,[lower,product,upper]);
  assert.deepEqual(ref.hits.slice(0,2),[!!pass,!!all]);
  cases.push({r:defaultR,g:defaultG,d,ref});
}
assert(examples.every(d=>cases.some(x=>x.d===BigInt(d))));
const rows=examples.map(d=>cases.find(x=>x.d===BigInt(d)).ref);

for(const [rate,goal] of [
  ["100","100"],["100","0"],["0","0"],["0","0.000001"],["50","12.5"],
  ["50","12.500001"],["99","90"],["90","75"],["80","20"],["99.99","99.7503"],
  ["99.99","36.786105"],["99.99","36.786104"],["0.000001","0.000001"],
  ["99.999999","99"],["99.999999","99.999999"],["99.999998","98.765432"],
  ["99.123456","0.000001"],["12.345678","0"],["90.000001","89.999999"]
]){
  const r=parse(rate),g=parse(goal);
  for(const d of [1,2,3,4,10,11,17,25,26,63,99,100,512,1000,10000]){
    cases.push({r,g,d:BigInt(d),ref:exact(r,g,d)});
  }
}

async function compareNumerics(page){
  const input=cases.map(({r,g,d})=>[String(r),String(g),String(d)]);
  const results=await page.evaluate(inputs=>inputs.map(row=>{
    const [r,g,d]=row.map(BigInt);
    const scores=outcomes(r,g,d),max=maxima(r,g);
    return {
      labels:scores.map(x=>x.label),hits:scores.map(x=>x.hit),
      product:max.independent===null?"unlimited":String(max.independent),
      robust:max.robust===null?"unlimited":String(max.robust)
    };
  }),input);
  const checked=new Set();
  cases.forEach(({r,g,d,ref},i)=>{
    const found=results[i],key=[r,g].join("/");
    assert.deepEqual(found.labels,ref.labels,"Exact digits at "+key+" d="+d);
    assert.deepEqual(found.hits,ref.hits,"Goal checks at "+key+" d="+d);
    if(!checked.has(key)){
      checkMaximum(r,g,found.product,found.robust);
      checked.add(key);
    }
  });
}
// Enumerate all two-point distributions of the success count with the
// prescribed mean. A uniform subset within each count preserves each rate.
async function compareShare(page){
  const samples=[];
  for(let n=1;n<=8;n++)for(let a=0;a<=10;a++)for(let q=1;q<=10;q++){
    const ratios=[];
    for(let x=0;x<=n;x++)for(let y=x+1;y<=n;y++){
      if(x*10>n*a || y*10<n*a)continue;
      const massX=10*y-n*a,massY=n*a-10*x;
      ratios.push([(x*10>=q*n?massX:0)+(y*10>=q*n?massY:0),massX+massY]);
    }
    ratios.sort(([x,u],[y,v])=>x*v-y*u);
    samples.push({n,a,q,min:ratios[0],max:ratios[ratios.length-1]});
  }
  const outputs=await page.evaluate(samples=>samples.map(({n,a,q})=>{
    const v=shareRange(BigInt(n),BigInt(a)*UNIT/10n,BigInt(q)*UNIT/10n);
    return [v.low.map(String),v.high.map(String)];
  }),samples);
  samples.forEach(({min,max},i)=>[min,max].forEach(([num,den],j)=>{
    const [x,y]=outputs[i][j].map(BigInt);
    assert.equal(x*BigInt(den),y*BigInt(num),"Mixture endpoints "+i);
  }));
}
async function main(){
  const {browser,page,click}=await openBrowser();
  const file=pathToFileURL(path.join(paper,"services.html")).href;
  const index=pathToFileURL(path.join(paper,"index.html")).href;
  const issues=[];
  page.on("pageerror",e=>issues.push(e.message));
  page.on("console",e=>{if(e.type()==="error")issues.push(e.text())});
  await page.route(/^https?:/,route=>{
    issues.push("Unexpected network request "+route.request().url());
    return route.abort();
  });
  const text=id=>page.locator("#"+id).textContent();
  const fill=(id,v)=>page.locator("#"+id).fill(String(v));
  const value=id=>page.locator("#"+id).inputValue();
  const attr=(id,key)=>page.locator("#"+id).getAttribute(key);
  const group=n=>BigInt(n).toLocaleString("en-US");
  async function language(lang){
    const data=await page.evaluate(()=>{
      const list=s=>Array.from(document.querySelectorAll(s));
      const ids=list("[id]").map(el=>el.id);
      return {
        lang:document.documentElement.lang,
        href:$("back").href,article:$("article").href,title:document.title,
        unique:new Set(ids).size===ids.length,
        refs:list("[aria-labelledby],[aria-describedby]").every(e=>
          ["aria-labelledby","aria-describedby"].every(k=>!e.hasAttribute(k)||
            e.getAttribute(k).split(" ").every(id=>ids.includes(id)))),
        inputs:list("input").every(e=>e.labels.length),
        buttons:list("button").every(e=>e.textContent.trim()||e.getAttribute("aria-label")),
        translations:list("[data-en]").every(e=>e.dataset.en&&e.textContent&&
          (document.documentElement.lang!=="en"||e.textContent===e.dataset.en))
      };
    });
    assert.equal(data.lang,lang);
    assert.equal(await attr(lang,"aria-pressed"),"true");
    assert(data.title.includes(lang==="ja"?"全サービス":"Availability of all services"));
    assert.equal(data.href,index+"?lang="+lang+"#try");
    assert.equal(data.article,new URL("read-"+lang+".html#sec-services",file).href);
    assert(data.inputs&&data.buttons&&data.refs&&data.unique&&data.translations,JSON.stringify(data));
  }
  async function screen(d,r=defaultR,g=defaultG){
    const data=await page.evaluate(()=>{
      const summaries=["product","lower","upper"].map(id=>$(id));
      return {
        counts:[$("asCount").textContent,$("demandCount").textContent],
        labels:summaries.map(e=>e.textContent),
        hits:summaries.map(e=>e.dataset.hit==="true"),
        max:[$("productMax").dataset.max,$("robustMax").dataset.max],
        warn:!$("warning").hidden,error:!$("error").hidden,
        plus:$("plus").disabled,minus:$("minus").disabled,
        rows:Array.from($("examples").tBodies[0].rows,row=>{
          const cells=Array.from(row.cells).slice(2);
          return {
            id:row.id,sel:row.querySelector("button").getAttribute("aria-pressed"),
            counts:Array.from(row.cells[1].children,e=>e.textContent),
            labels:cells.map(e=>e.textContent),hits:cells.map(e=>e.dataset.hit==="true")
          };
        })
      };
    });
    const ref=exact(r,g,d);
    assert.deepEqual(data.counts,[group(9*d),group(2*d)]);
    assert.deepEqual(data.labels,ref.labels);
    assert.deepEqual(data.hits,ref.hits);
    checkMaximum(r,g,...data.max);
    assert.equal(data.warn,r!==defaultR);
    assert(!data.error);
    assert.equal(data.plus,d===111111);
    assert.equal(data.minus,d===1);
    assert.equal(data.rows.length,examples.length);
    if(r===defaultR&&g===defaultG){
      assert.deepEqual(data.max,["25","25"]);
      for(const [i,n] of examples.entries()){
        assert.deepEqual(data.rows[i],{
          id:"d"+n,sel:String(n===d),counts:[group(9*n),group(2*n)],
          labels:rows[i].labels,hits:rows[i].hits
        });
      }
    }
  }
  async function layout(width,scheme){
    await page.setViewportSize({width,height:850});
    await page.emulateMedia({colorScheme:scheme});
    await page.waitForFunction(()=>{
      const chart=$("chart");
      return chart.clientWidth===chart.viewBox.baseVal.width&&
        chart.clientHeight===chart.viewBox.baseVal.height&&chart.querySelectorAll("circle").length===1;
    },undefined,{timeout:5000});
    const check=await page.evaluate(()=>{
      const elts=Array.from(document.querySelectorAll("input,button,.panel,td,.figure,.limit"));
      const chart=$("chart").getBoundingClientRect();
      const texts=Array.from($("chart").querySelectorAll("text"));
      return {
        overflow:document.documentElement.scrollWidth-window.innerWidth,
        clipped:elts.filter(el=>{
          const r=el.getBoundingClientRect();
          return r.left< -1||r.right>window.innerWidth+1;
        }).map(el=>el.id||el.tagName),
        chartLabels:texts.filter(el=>{
          const b=el.getBoundingClientRect();
          return b.left<chart.left-2||b.right>chart.right+2||
            b.top<chart.top-2||b.bottom>chart.bottom+2;
        }).map(el=>el.textContent),
        curve:$("chart").querySelector(".curve").points.length,
        theme:getComputedStyle(document.documentElement).colorScheme
      };
    });
    assert(check.overflow<=1,"Horizontal overflow at "+width);
    assert.deepEqual(check.clipped,[],"Clipped UI at "+width);
    assert.deepEqual(check.chartLabels,[],"Chart labels at "+width);
    assert(check.curve>100);
    assert.equal(check.theme,scheme);
  }
  async function controls(){
    await click("#plus");
    await screen(26);
    await click("#minus");
    await screen(25);
    await page.locator("#d").press("ArrowUp");
    await screen(26);
    await page.locator("#d").press("ArrowDown");
    await screen(25);
    for(const d of examples){
      await click("#d"+d+" button");
      await screen(d);
    }
    await click("#productMax");
    await screen(25);
    await fill("d","111,111");
    await screen(111111);
    await click("#robustMax");
    await screen(25);
    await fill("d","１０００");
    await screen(1000);
    await fill("d","10000");
    await fill("goal","36.786105");
    await screen(10000,defaultR,parse("36.786105"));
    assert.equal(await attr("product","data-hit"),"false");
    await fill("goal","36,786104");
    await screen(10000,defaultR,parse("36.786104"));
    assert.equal(await attr("product","data-hit"),"true");
    await click("#reset");
    await fill("goal","99.7503");
    await screen(25,defaultR,parse("99.7503"));
    assert.equal(await text("productMax"),"24");
    for(const [rate,goal] of [["80","20"],["50","12.5"],["100","100"],["0","0"],["0","1"],
      ["0.000001","0.000001"],["99.999999","99"]]){
      await fill("r",rate);
      await fill("goal",goal);
      await screen(25,parse(rate),parse(goal));
    }
    assert.equal(await text("productMax"),"1,005,033");
    assert.equal(await text("robustMax"),"1,000,000");
    assert(await page.locator("#limitHint").isVisible());
    assert(await page.locator("#productMax").isDisabled());
    await click("#ja");
    await language("ja");
    await screen(25,parse("99.999999"),parse("99"));
    await click("#en");
    await language("en");
    await fill("r","50");
    await fill("goal","12.5");
    await click("#productMax");
    await screen(3,parse("50"),parse("12.5"));
    await click("#robustMax");
    await screen(1,parse("50"),parse("12.5"));
    for(const [id,bad] of [["d","0"],["d","111112"],["d","-1"],["d","1.2"],["d",""],["d","1,5"],
      ["r","100.000001"],["r",""],["r","-0.01"],["goal","1e2"],["goal","100.0000001"],["goal","%"]]){
      await fill(id,bad);
      assert.equal(await attr(id,"aria-invalid"),"true");
      assert(await page.locator("#error").isVisible());
      for(const key of ["product","lower","upper"])assert.equal(await text(key),"—");
      assert.equal(await page.locator("#chart .curve").count(),0);
      if(id!=="d"){
        assert.equal(await text("productMax"),"—");
        assert.equal(await text("robustMax"),"—");
        assert.equal(await page.locator("#examples [data-hit=true]").count(),0);
      }
      await click("#reset");
    }
    assert.equal(await value("d"),"25");
    assert.equal(await value("r"),showRate(defaultR));
    assert.equal(await value("goal"),showRate(defaultG));
    await screen(25);
  }
  try{
    await page.goto(file);
    await language("ja");
    await screen(25);
    await compareNumerics(page);
    await compareShare(page);
    await click("#largeCoverage");
    assert.equal(await text("averageShare"),"99.99%");
    assert.equal(await text("allowance"),"111");
    assert.equal(await text("shareLow"),"90.079375%");
    assert.equal(await text("shareHigh"),"100%");
    assert((await text("shareExact")).includes("144127/160000"));
    await click("#allCoverage");
    assert.equal(await text("shareLow"),await text("lower"));
    assert.equal(await text("shareHigh"),await text("upper"));
    for(const invalid of ["0","100.000001","-1",""]){
      await fill("q",invalid);
      assert.equal(await attr("q","aria-invalid"),"true");
      assert.equal(await text("shareLow"),"—");
    }
    await click("#reset");
    assert.equal(await value("q"),"99.9");
    await click("#en");
    await language("en");
    await controls();
    for(const lang of ["ja","en"]){
      await page.goto(file+"?case=services&lang="+lang);
      await language(lang);
      await screen(25);
      await click("#explain");
      assert.equal(new URL(page.url()).hash,"#model");
      assert(await page.locator("#model[open] .method").isVisible());
      for(const w of [320,360,390,510,576,680,720,721,837,969,970,1080,1280,1440]){
        await layout(w,w%3===0?"dark":"light");
      }
      await click("#d111111 button");
      await screen(111111);
      await fill("r","99.999999");
      await fill("goal","99");
      for(const w of [1024,768,540,390,320])await layout(w,"dark");
      await click("#back");
      await page.waitForURL(index+"?lang="+lang+"#try");
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
      assert(await page.locator("#try").isVisible());
    }
    for(const lang of ["ja","en"]){
      await page.goto(file+"?case=services&lang="+lang);
      await click("#article");
      await page.waitForURL(new URL("read-"+lang+".html#sec-services",file).href);
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
      assert.equal(await page.locator("#sec-services").count(),1);
    }
    assert.deepEqual(issues,[]);
    console.log(cases.length+" independent power and threshold checks matched exact integers. All "+csv.length+" CSV rows, both languages, offline links and layouts passed.");
  }finally{
    await browser.close();
  }
}
main().catch(error=>{console.error(error);process.exitCode=1});
