/* Offline check against all small subsets of the survey demands and both
   kinds of dependence. Use integer transports and a linear scan here, not
   the page's event formulas, inverse thresholds or binary search. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {openBrowser}=require("./browser.cjs");

const paper=path.resolve(__dirname,"..");
const examples=JSON.parse(fs.readFileSync(path.join(paper,"data/shares.json"),"utf8"));
assert.equal(examples.length,3);
assert.deepEqual(examples.map(x=>x.demands[0].paths),[
  [[1,2],[600,2],[3,4]],[[1,2],[3,4]],[[1,600,2],[3,4]]
]);
for(const x of examples){
  assert.deepEqual(x.demands.map(d=>d.receiver),[999,1000]);
  assert.deepEqual(x.demands[1].paths,[[5,6],[7,8]]);
  assert.deepEqual(x.policies.slice(0,2),[[999,"pqOnly"],[1000,"pqOnly"]]);
  assert.deepEqual([x.population.length,x.installed.length,x.signed.length],[1000,900,598]);
  assert.equal(x.losses,1);
  assert.deepEqual(x.signed,Array.from({length:598},(_,i)=>i+2));
  assert([1,600].every(v=>x.installed.includes(v)));
}

function subsets(ids){
  return Array.from({length:2**ids.length},(_,mask)=>ids.filter((x,i)=>mask&(1<<i)));
}
const sum=arr=>arr.reduce((x,y)=>x+y,0n);
function canonical(n,d){
  function gcd(a,b){return b===0n?a:gcd(b,a%b)}
  const g=gcd(n,d);
  return d===g?String(n/g):String(n/g)+"/"+String(d/g);
}
function parts(value){
  const [a,b=""]=String(value).replace(",",".").split(".");
  return [BigInt(a+b),10n**BigInt(b.length+2)];
}

const outages=[[],[2],[3],[2,3]];
function masses(p,q){
  const [a,b]=parts(p),[c,d]=parts(q);
  const none=b*d-2n*a*d+c*b,each=a*d-c*b,both=c*b;
  assert(none>=0n&&each>=0n&&both>=0n);
  return [none,each,each,both];
}

// Drop irrelevant signers of the large example. All signers on any
// candidate path remain. A filler is a member of G or H, never both.
function inspect(demands,g,h){
  const active=[2,3,4,5,6,7,8,...g,...h];
  const serves=down=>demands.every(d=>d.paths.some(path=>path.every(v=>
    active.includes(v)&&!down.includes(v))));
  return {ready:active.every(v=>serves([v])),success:outages.map(serves)};
}

// Uniform marginals over subsets. Scaling by lcm(rows, cols) makes both
// margins integral. Transportation polytopes with these margins have
// integral vertices, so checking every feasible integer matrix includes
// the extremes. Cache by matrix dimensions for the n ≤ 4 audit.
const transports=new Map();
function matrices(rows,cols){
  const key=rows+"x"+cols;
  if(transports.has(key))return transports.get(key);
  function gcd(a,b){return b===0?a:gcd(b,a%b)}
  const unit=gcd(rows,cols);
  const cells=Array(rows*cols).fill(0);
  const needs=Array(cols).fill(rows/unit);
  const solutions=[];
  function fill(index,remaining){
    if(index===cells.length){
      assert(needs.every(x=>x===0));
      solutions.push(cells.slice());
      return;
    }
    const col=index%cols,lastCol=col===cols-1,lastRow=index>=cells.length-cols;
    const least=lastCol?remaining:lastRow?needs[col]:0;
    for(let value=least;value<=Math.min(remaining,needs[col]);value++){
      cells[index]=value;
      needs[col]-=value;
      fill(index+1,lastCol?cols/unit:remaining-value);
      needs[col]+=value;
    }
  }
  fill(0,cols/unit);
  assert(solutions.length>0);
  transports.set(key,solutions);
  return solutions;
}

const enumerated=new Map();
function placements(n,k,l,i,linked){
  const key=[n,k,l,i,linked].join("_");
  if(enumerated.has(key))return enumerated.get(key);
  const G=subsets(Array.from({length:n},(_,v)=>v===0?1:1000+v)).filter(a=>a.length===k);
  const H=subsets(Array.from({length:n},(_,v)=>v===0?600:2000+v)).filter(a=>a.length===l);
  const plans=G.flatMap(g=>H.map(h=>inspect(examples[i].demands,g,h)));
  // Coalesce rows with identical service for all outages to avoid repeating
  // the loss-transport calculation for equivalent group couplings.
  const labels=plans.map(plan=>JSON.stringify(plan));
  const classes=Array.from(new Set(labels));
  const indices=labels.map(label=>classes.indexOf(label));
  const variants=new Map();
  const all=linked?matrices(G.length,H.length):[Array(plans.length).fill(1)];
  for(const matrix of all){
    const counts=Array(classes.length).fill(0);
    for(let j=0;j<matrix.length;j++)counts[indices[j]]+=matrix[j];
    variants.set(counts.join(","),counts);
  }
  const result={plans:classes.map(s=>JSON.parse(s)),variants:[...variants.values()].map(a=>a.map(BigInt))};
  enumerated.set(key,result);
  return result;
}

// Coupling with fixed full marginals. At most one outage column has
// nonconstant service. Assign that column to working placements first
// (or last), respecting each placement's mass, then fill the remaining
// columns in any order. Every assignment is checked for both margins.
function coupling(plans,weights,loss,maximum){
  const remaining=weights.map(w=>w*sum(loss));
  const columns=loss.map((w,j)=>({j,mass:w*sum(weights),
    varying:new Set(plans.map(plan=>plan.success[j])).size>1}));
  assert(columns.filter(col=>col.varying).length<=1);
  columns.sort((a,b)=>Number(b.varying)-Number(a.varying));
  let good=0n;
  for(const {j,mass} of columns){
    let need=mass;
    const indices=plans.map((_,i)=>i);
    indices.sort((a,b)=>(maximum?-1:1)*(Number(plans[a].success[j])-Number(plans[b].success[j])));
    for(const i of indices){
      const allocation=remaining[i]<need?remaining[i]:need;
      remaining[i]-=allocation;
      need-=allocation;
      if(plans[i].success[j])good+=allocation;
    }
    assert.equal(need,0n);
  }
  assert.equal(sum(remaining),0n);
  return good;
}
function assess(sample,loss,goal){
  const {plans,variants}=sample;
  const count=sum(variants[0]),den=count*sum(loss);
  const [g,d]=parts(goal);
  let lowR=count,highR=0n,lowA=den,highA=0n,lower=den,upper=0n;
  for(const weights of variants){
    assert.equal(sum(weights),count);
    const ready=sum(plans.map((o,i)=>o.ready?weights[i]:0n));
    const available=sum(plans.map((o,i)=>weights[i]*sum(loss.filter((_,j)=>o.success[j]))));
    const least=coupling(plans,weights,loss,false),most=coupling(plans,weights,loss,true);
    assert(least<=available&&available<=most&&most<=den);
    if(ready<lowR)lowR=ready;
    if(ready>highR)highR=ready;
    if(available<lowA)lowA=available;
    if(available>highA)highA=available;
    if(least<lower)lower=least;
    if(most>upper)upper=most;
  }
  return {
    values:[canonical(lowR,count),canonical(highR,count),canonical(lowA,den),canonical(highA,den),
      canonical(lower,den),canonical(upper,den)],
    pass:lowA*d>=den*g,robust:lower*d>=den*g
  };
}

const scenarios=[
  ["1","0.01","99.75"],["1","1","99.75"],["1","0","99"],["1","0","100"],
  ["1","0.01","99.99"],["1","0.01","99.990000000000000001"],
  ["25","0","87.5"],["25","0","87.50000000000000001"],["25","12.5","87.5"],
  ["62.5","25","60"],["80","60","40"],["100","100","0"],["100","100","1"],
  ["0","0","100"],["50","0","50.00000000000000001"]
];
const span=n=>Array.from({length:n},(_,i)=>i);
const axis=span(3);
function smallGrid(){
  const cases=[];
  for(let n=1;n<=4;n++){
    const patterns=["G".repeat(n)+"H".repeat(n),"GH".repeat(n),"H".repeat(n)+"G".repeat(n)];
    for(const i of axis)for(const j of axis)for(const linked of [false,true]){
      const sequence=span(2*n+1).map(m=>{
        const picked=patterns[j].slice(0,m).split("");
        const k=picked.filter(c=>c==="G").length,l=picked.filter(c=>c==="H").length;
        return {sample:placements(n,k,l,i,linked),k,l};
      });
      for(const [p,q,g] of scenarios){
        const loss=masses(p,q);
        const rows=sequence.map(({sample,k,l})=>({k,l,...assess(sample,loss,g)}));
        const first=field=>{
          const m=rows.findIndex(r=>r[field]);
          return m===-1?null:String(m);
        };
        cases.push({
          input:{n,i,j,linked,p,q,g},
          expect:[first("pass"),first("robust"),rows.map(row=>[row.k,row.l,...row.values])]
        });
      }
    }
  }
  return cases;
}

// Independent full-size check of default minimum counts, by linear scan.
// Count all pairs of ranks. For unknown group dependence, also count same
// and reversed ranks to get the two extremes. All products here are exact
// integers below 2^53, even at 151,000 candidates per group.
function scan(n,linked,robust){
  const d=n*n;
  assert(Number.isSafeInteger(10000*d));
  const result=Array(9).fill(null);
  for(const j of axis){
    let k=0,l=0;
    for(let m=0;m<=2*n;m++){
      const cells=[
        linked?n*Math.max(k,l):d-(n-k)*(n-l),
        k*n,
        linked?n*Math.max(0,m-n):k*l
      ];
      for(const i of axis){
        const index=3*i+j;
        if(result[index]!==null)continue;
        // Of 10,000 outage draws, 9,900 already serve. 99 benefit from a
        // backup. With free coupling, assign those to failed placements first.
        const useful=robust?Math.max(0,99*d-(d-cells[i])*10000):99*cells[i];
        if(9900*d+useful>=9975*d)result[index]=String(m);
      }
      if(j===0?k<n:j===1?m%2===0:l===n)k++;else l++;
    }
  }
  assert(!result.includes(null));
  return result;
}

async function compareEnumeration(page){
  const cases=smallGrid();
  const found=await page.evaluate(inputs=>inputs.map(({n,i,j,linked,p,q,g})=>{
    const size=BigInt(n),a=percent(p),b=percent(q),target=percent(g);
    const minima=[false,true].map(worst=>{
      const answer=minimum(size,i,j,required(a,b,target,worst),linked);
      return answer===null?null:String(answer);
    });
    const stages=Array.from({length:2*n+1},(_,m)=>{
      const {k,l}=quota(size,BigInt(m),j);
      const s=score(size,BigInt(m),i,j,a,b,linked);
      return [Number(k),Number(l),...[s.R,s.Rmax,s.product,s.productMax,s.lower,s.upper].map(exact)];
    });
    return [...minima,stages];
  }),cases.map(x=>x.input));
  cases.forEach(({input,expect},i)=>assert.deepEqual(found[i],expect,JSON.stringify(input)));
  return cases.reduce((s,entry)=>s+entry.expect[2].length,0);
}

async function main(){
  const {browser,page,click}=await openBrowser();
  const file=pathToFileURL(path.join(paper,"scale.html")).href;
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
  const pressed=id=>page.locator("#"+id).getAttribute("aria-pressed");
  const minima=()=>page.locator("#minTable button").evaluateAll(xs=>xs.map(x=>x.dataset.m));
  const exactRow=async suffix=>page.locator("#exact"+suffix+" td").allTextContents();
  async function language(lang){
    const data=await page.evaluate(()=>{
      const all=sel=>Array.from(document.querySelectorAll(sel));
      const ids=all("[id]").map(el=>el.id);
      return {
        lang:document.documentElement.lang,
        href:$("back").href,article:$("article").href,
        title:document.title,unique:new Set(ids).size===ids.length,
        labels:all("input").every(el=>el.labels.length||el.hasAttribute("aria-labelledby")),
        names:all("button").every(el=>el.textContent.trim()||el.getAttribute("aria-label")),
        references:all("[aria-labelledby],[aria-describedby]").every(el=>
          ["aria-labelledby","aria-describedby"].every(attr=>!el.hasAttribute(attr)||
            el.getAttribute(attr).split(" ").every(id=>ids.includes(id)))),
        translated:all("[data-en]").every(el=>el.dataset.en&&el.textContent&&
          (document.documentElement.lang!=="en"||el.dataset.en===el.textContent))
      };
    });
    assert.equal(data.lang,lang);
    assert.equal(await pressed(lang),"true");
    assert(data.title.includes(lang==="en"?"Which group":"どの群"));
    assert.equal(data.href,index+"?lang="+lang+"#try");
    assert.equal(data.article,new URL("read-"+lang+".html#sec-scale",file).href);
    assert(data.labels&&data.names&&data.unique&&data.references&&data.translated,JSON.stringify(data));
  }
  async function layout(width,scheme){
    await page.setViewportSize({width,height:840});
    await page.emulateMedia({colorScheme:scheme});
    const check=await page.evaluate(()=>{
      const elements=Array.from(document.querySelectorAll("button,input,.panel,.metrics,.score,td,th,.track"))
        .filter(e=>e.getClientRects().length);
      return {
        overflow:document.documentElement.scrollWidth-window.innerWidth,
        clipped:elements.filter(el=>{
          const r=el.getBoundingClientRect();
          return r.left< -1||r.right>window.innerWidth+1;
        }).map(el=>el.id||el.tagName),
        theme:getComputedStyle(document.documentElement).colorScheme
      };
    });
    assert(check.overflow<=1,"Horizontal overflow at "+width+"px");
    assert.deepEqual(check.clipped,[],"Clipped controls at "+width+"px");
    assert.equal(check.theme,scheme);
  }
  async function defaults(){
    assert.equal(await value("n"),"151");
    assert.equal(await value("m"),"151");
    assert.equal(await value("p"),"1");
    assert.equal(await value("q"),"0.01");
    assert.equal(await value("goal"),"99.75");
    for(const id of ["small","product","separate","half"])assert.equal(await pressed(id),"true");
    assert.equal(await text("cutoff"),"≈75.75758%");
    assert.equal(await text("ceiling"),"99.99%");
    assert.match(await text("population"),/900.*598.*302/);
    assert.match(await text("bothCuts"),/25\/33.*1247\/1250/);
    assert.deepEqual(await minima(),["115","154","115","115","229","266","266","263","266"]);
    assert.deepEqual(await page.locator("#minTable .best").evaluateAll(els=>els.map(e=>e.id)),
      ["min00","min02","min10","min21"]);
    assert.deepEqual(await page.locator(".score.meets").evaluateAll(els=>els.map(e=>e.id)),
      ["score00","score02","score10"]);
    assert.deepEqual(await page.locator("#split tr td:last-child").allTextContents(),["0","75","151"]);
    assert.equal(await text("stage"),"m = 151");
    assert.equal(await text("eligibleShare"),"50%");
    assert.equal(await text("signedShare"),"74.9%");
    assert.equal(await text("signedCounts"),"(749 / 1,000)");
    assert.match(await text("difference"),/24\.999/);
    assert.equal((await exactRow("01"))[0],"17101/22801");
    assert.equal((await exactRow("11"))[0],"76/151");
    assert.equal((await exactRow("21"))[0],"5700/22801");
    assert.equal(await page.locator(".track b:visible").count(),9);
  }
  async function compareSizes(){
    for(const n of [151,151000]){
      await click(n===151?"#small":"#large");
      assert.equal(await value("n"),String(n));
      assert.equal(await value("m"),String(n));
      assert.equal(await text("eligibleShare"),"50%");
      assert.equal(await text("signedShare"),"74.9%");
      assert.equal(await text("signedCounts"),n===151?"(749 / 1,000)":"(749,000 / 1,000,000)");
      if(n===151000)assert.match(await text("population"),/900,000.*598,000.*302,000/);
      for(const linked of [false,true]){
        await click(linked?"#linked":"#separate");
        for(const robust of [false,true]){
          await click(robust?"#robust":"#product");
          const expected=scan(n,linked,robust);
          assert.deepEqual(await minima(),expected,[n,linked,robust].join(","));
          assert.equal(await text("cutoff"),robust?"99.76%":"≈75.75758%");
          assert.equal(await page.locator("#groupNote").isVisible(),linked||robust);
          const r=await exactRow("21");
          if(linked){
            assert.equal(new Set(expected.slice(6)).size,1);
            assert.match(await text("difference"),/same lower bound/);
            assert.equal(r[0],n===151?"0 – 75/151":"0 – 1/2");
            assert.equal(r[1],n===151?"99/100 – 60093/60400":"99/100 – 19899/20000");
            assert.equal(r[2],"99/100");
            assert.equal(r[3],"9999/10000");
          }
          if(!linked&&!robust){
            for(const [suffix,small,large] of [["00","71.3%","71.2394%"],["01","75.2%","75.1306%"],
                ["20","86.4%","86.3394%"],["21","86.1%","86.0858%"]]){
              await click("#min"+suffix);
              assert.equal(await text("signedShare"),n===151?small:large);
            }
          }
          // Select a displayed boundary in each scenario and test both sides.
          await click("#min01");
          assert.equal(await value("m"),expected[1]);
          assert.equal(await page.locator("#score01.meets").count(),1);
          await fill("m",BigInt(expected[1])-1n);
          assert.equal(await page.locator("#score01.meets").count(),0);
          await click("#half");
        }
      }
    }
  }

  async function controls(){
    await click("#reset");
    await click("#none");
    assert.equal(await text("signedShare"),"59.8%");
    assert.equal(await text("eligibleShare"),"0%");
    assert.equal(await value("m"),"0");
    assert.equal(await page.locator(".score.meets").count(),0);
    await click("#all");
    assert.equal(await value("m"),"302");
    assert.equal(await text("signedShare"),"90%");
    assert.equal(await text("eligibleShare"),"100%");
    assert.equal(await page.locator(".score.meets").count(),9);
    await click("#half");
    await page.locator("#position").press("ArrowRight");
    assert.equal(await value("m"),"152");
    await page.locator("#position").press("ArrowLeft");
    assert.equal(await value("m"),"151");
    await fill("n","４");
    assert.equal(await value("m"),"4");
    assert.match(await text("population"),/N = 2n = 8$/);
    assert(!/900|598/.test(await text("population")));
    assert.equal(await text("eligibleShare"),"50%");
    assert(!await page.locator("#signedShare").isVisible());
    assert.equal(await text("signedCounts"),"");
    await fill("p","25");
    await fill("q","0");
    await fill("goal","87,5");
    assert.equal(await text("cutoff"),"50%");
    assert.equal((await minima())[0],"2");
    await fill("goal","87.500000000000000000001");
    assert.equal((await minima())[0],"3");
    assert.equal(await text("cutoff"),"≈50%");
    await fill("goal","75");
    assert.deepEqual(await minima(),Array(9).fill("0"));
    await click("#min22");
    assert.equal(await value("m"),"0");
    assert.equal(await page.locator(".score.meets").count(),9);
    await fill("goal","75.00000000000000000001");
    assert.equal(await page.locator(".score.meets").count(),0);
    await click("#reset");
    await fill("q","1");
    assert.equal(await text("cutoff"),"Unreachable");
    assert.equal(await page.locator("#minTable button:disabled").count(),9);
    assert.equal(await page.locator(".track b:visible").count(),0);
    await click("#robust");
    await click("#linked");
    await click("#all");
    assert.equal(await page.locator(".score.meets").count(),0);
    await fill("goal","99");
    assert.deepEqual(await minima(),Array(9).fill("0"));
    await click("#reset");
    for(const [id,bad] of [["n","0"],["n","1.5"],["n","-1"],["n",""],["p","120"],["q","1.00001"],
      ["goal","1e2"],["p","-0.1"],["q",""],["goal","100.0000000000001"],["q","0/1"]]){
      await fill(id,bad);
      assert.equal(await page.locator("#"+id).getAttribute("aria-invalid"),"true");
      if(id==="n"){
        assert.equal(await text("eligibleShare"),"—");
        assert(!await page.locator("#signedBasis").isVisible());
        assert.equal(await text("signedCounts"),"");
      }
      assert(await page.locator("#fault").isVisible());
      assert.equal(await text("cutoff"),"—");
      assert.equal(await page.locator("#minTable button:disabled").count(),9);
      assert.equal(await page.locator(".score.meets").count(),0);
      await click("#reset");
    }
    await fill("p","80");
    assert(await page.locator("#fault").isVisible());
    await fill("q","60");
    assert(!(await page.locator("#fault").isVisible()));
    await click("#reset");
    for(const m of ["", "-1","0.5","303"]){
      await fill("m",m);
      assert(await page.locator("#badM").isVisible());
      assert.equal(await text("eligibleShare"),"—");
      assert.equal(await text("signedShare"),"—");
      assert.equal(await text("signedCounts"),"");
      assert.equal(await page.locator(".score.meets").count(),0);
      assert.deepEqual(await exactRow("01"),Array(4).fill("—"));
      assert.equal((await minima())[1],"154");
    }
    await click("#min01");
    assert.equal(await value("m"),"154");
    assert(!(await page.locator("#badM").isVisible()));

    // Much larger than Number.MAX_SAFE_INTEGER. A single extra signer is
    // still distinguishable even though the slider is coarsened.
    const huge=10n**28n;
    await fill("n",huge);
    await fill("p","25");
    await fill("q","0");
    await fill("goal","87.5");
    await click("#linked");
    assert.equal(await value("m"),String(huge));
    assert(await page.locator("#coarse").isVisible());
    const h=huge/2n;
    assert.deepEqual(await minima(),[h,huge-1n,h,h,huge-1n,3n*h,3n*h,3n*h,3n*h].map(String));
    await fill("m",huge-2n);
    assert.equal(await page.locator("#score01.meets").count(),0);
    await click("#min01");
    assert.equal(await page.locator("#score01.meets").count(),1);
    assert.equal(await value("m"),String(huge-1n));
    await click("#robust");
    assert.deepEqual((await minima()).slice(6),Array(3).fill(String(huge*15n/8n)));
    await click("#ja");
    await language("ja");
    assert.equal(await value("m"),String(huge-1n));
    assert.equal(await pressed("linked"),"true");
    assert.equal(await pressed("robust"),"true");
    assert.match(await text("groupNote"),/群間依存に関する下限/);
    await click("#en");
    await language("en");
    await click("#reset");
    await defaults();
  }

  try{
    await page.goto(file);
    await language("ja");
    await defaults();
    const count=await compareEnumeration(page);
    await click("#en");
    await language("en");
    await compareSizes();
    await controls();
    for(const lang of ["ja","en"]){
      await page.goto(file+"?case=scale&lang="+lang);
      await language(lang);
      await defaults();
      await click("#explain");
      assert.equal(new URL(page.url()).hash,"#method");
      assert(await page.locator("#method[open] .method").isVisible());
      await click("#numbers summary");
      assert(await page.locator("#exactTable").isVisible());
      for(const width of [320,360,390,466,540,620,768,964,965,1024,1280,1440]){
        await layout(width,width%3===0?"dark":"light");
      }
      await click("#large");
      await click("#linked");
      await click("#robust");
      for(const width of [1440,1024,965,768,540,390,320]){
        await layout(width,width%3===0?"light":"dark");
      }
      await click("#back");
      await page.waitForURL(index+"?lang="+lang+"#try");
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
      assert(await page.locator("#try").isVisible());
      await page.goto(file+"?case=scale&lang="+lang);
      await click("#article");
      await page.waitForURL(new URL("read-"+lang+".html#sec-scale",file).href);
      assert.equal(await page.locator("#sec-scale").count(),1);
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
    }
    assert.deepEqual(issues,[]);
    console.log(count+" small-stage checks matched explicit subsets, group transports and outages. All 72 default minima matched linear scans. Bilingual layout, controls and offline links passed.");
  }finally{
    await browser.close();
  }
}
main().catch(error=>{console.error(error);process.exitCode=1});
