/* Offline browser regression. The reference enumerates the survey's actual
   candidate sets, individual signer losses and four sampled outage states.
   It does not use the page's backup shortcut, availability identity, or
   closed-form dependence bounds. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {openBrowser}=require("./browser.cjs");

const paper=path.resolve(__dirname,"..");
const first=JSON.parse(fs.readFileSync(path.join(paper,"../examples/known-signers.json"),"utf8"))[0];
const extras=first.installed.filter(x=>!first.signed.includes(x));
assert.deepEqual(first.policies,[[6,"pqOnly"]]);
assert.deepEqual(first.signed,[1,4]);
assert.deepEqual(extras,[2,3,5,6]);
assert.deepEqual(first.demands,[{receiver:6,name:"192.0.2.0/24",paths:[[1,2],[1,3],[4]]}]);
const allOrders=[];
for(const i of extras)for(const j of extras)for(const k of extras)for(const l of extras){
  const order=[i,j,k,l];
  if(new Set(order).size===4)allOrders.push(order);
}
assert.equal(allOrders.length,24);
function subsets(ids){
  return Array.from({length:2**ids.length},(_,mask)=>ids.filter((x,i)=>mask&(1<<i)));
}
const outages=subsets(first.signed);
const uniformPlacements=subsets(extras);
const stages=[0,1,2,3,4];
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
function outageMasses(p,c){
  const [a,b]=parts(p),[mix,scale]=parts(c);
  return outages.map(lost=>{
    const independent=first.signed.reduce((w,x)=>w*(lost.includes(x)?a:b-a),1n);
    const same=lost.length===2?a:lost.length===0?b-a:0n;
    return (scale-mix)*independent+mix*same*b;
  });
}
function inspect(signers){
  const active=first.signed.concat(signers);
  const serves=down=>first.demands.every(d=>d.paths.some(xs=>
    xs.every(x=>active.includes(x)&&!down.includes(x))));
  return {ready:active.every(v=>serves([v])),success:outages.map(serves)};
}
const weightedPlans=stages.map(m=>allOrders.map(order=>inspect(order.slice(0,m))));
const uniformPlans=stages.map(m=>uniformPlacements.filter(xs=>xs.length===m).map(inspect));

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
function assess(plans,weights,loss,goal){
  const count=sum(weights),den=count*sum(loss);
  const ready=sum(plans.map((o,i)=>o.ready?weights[i]:0n));
  const available=sum(plans.map((o,i)=>weights[i]*sum(loss.filter((_,j)=>o.success[j]))));
  const lower=coupling(plans,weights,loss,false);
  const upper=coupling(plans,weights,loss,true);
  const [t,s]=parts(goal);
  assert(lower<=available&&available<=upper&&upper<=den);
  return {
    R:canonical(ready,count),A:canonical(available,den),
    lower:canonical(lower,den),upper:canonical(upper,den),
    pass:available*s>=den*t,robust:lower*s>=den*t
  };
}

// Invert the enumerated service test without using either UI formula.
// Put k tickets on adding AS 2 first and the rest on AS 5 first. These
// placements respectively pass and fail the one-loss test. Integer
// search uses a common grid for both the product crossing and the
// transport optimum. Check exact equality at each nontrivial crossing.
const cutoffs=new Map();
function referenceRequirements(loss,goal){
  const key=[...loss,goal].join(",");
  if(cutoffs.has(key))return cutoffs.get(key);
  const plans=[inspect([5]),inspect([2])];
  assert.deepEqual(plans.map(x=>x.ready),[false,true]);
  const service=plans.map(plan=>sum(loss.filter((_,j)=>plan.success[j])));
  const [a,b]=parts(goal),den=sum(loss);
  const stepCount=b*den*(service[1]-service[0]||1n);
  const first=(max,passes)=>{
    if(!passes(max))return null;
    let left=0n,right=max;
    while(left<right){
      const mid=(left+right)/2n;
      if(passes(mid))right=mid;
      else left=mid+1n;
    }
    if(left>0n)assert(!passes(left-1n));
    return left;
  };
  const crossing=worst=>{
    const successful=k=>worst?coupling(plans,[stepCount-k,k],loss,false):
      service[0]*(stepCount-k)+service[1]*k;
    const target=a*stepCount*den;
    const k=first(stepCount,n=>successful(n)*b>=target);
    if(k===null)return "none";
    if(k>0n)assert.equal(successful(k)*b,target);
    return canonical(k,stepCount);
  };
  // With signatures either both present or both absent, search for
  // the minimum number of successful windows out of b equally likely ones.
  const up=first(b,k=>assess([plans[1]],[1n],[k,0n,0n,b-k],goal).pass);
  const answer=[crossing(false),crossing(true),canonical(b-up,b)];
  cutoffs.set(key,answer);
  return answer;
}
const defaults={weights:["45","35","10","10"],p:"1",c:"0",goal:"99.75"};
function reference({weights,p,c,goal}){
  const loss=outageMasses(p,c);
  const weighted=allOrders.map(o=>BigInt(weights[extras.indexOf(o[0])]));
  const left=stages.map(m=>assess(weightedPlans[m],weighted,loss,goal));
  const right=stages.map(m=>assess(uniformPlans[m],uniformPlans[m].map(()=>1n),loss,goal));
  assert.deepEqual(right.map(o=>o.R),["0","1/2","5/6","1","1"]);
  return {
    requirements:referenceRequirements(loss,goal),
    minima:[left.findIndex(o=>o.pass),right.findIndex(o=>o.pass),
      left.findIndex(o=>o.robust),right.findIndex(o=>o.robust)],
    q:canonical(loss[3],sum(loss)),critical:canonical(loss[2],sum(loss)),
    rows:stages.map(m=>{
      const a=left[m],b=right[m];
      return [a.R,b.R,a.A,b.A,a.lower,a.upper,b.lower,b.upper,a.pass,b.pass];
    })
  };
}

async function main(){
  const {browser,page,click}=await openBrowser();
  const file=pathToFileURL(path.join(paper,"probability.html")).href;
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
  const ids=["minimum","uniformMinimum","lowerMinimum","uniformLowerMinimum"];
  const checkScreen=async(input,m)=>{
    const ref=reference(input);
    const screen=await page.evaluate(names=>{
      const byId=id=>document.getElementById(id);
      const rows=Array.from(document.querySelectorAll("#readout tr"));
      return {
        minima:names.map(id=>byId(id).dataset.min),
        requirements:["needProduct","needWorst","ceiling"].map(id=>byId(id).dataset.value),
        summary:["R","uniformR","A","uniformA"].map(id=>byId(id).dataset.value),
        range:[byId("bounds").dataset.lower,byId("bounds").dataset.upper],
        selected:byId("steps").querySelector("[aria-pressed=true]").dataset.m,
        orderStage:byId("orderStage").value,
        current:rows.findIndex(row=>row.dataset.current==="true"),
        q:byId("joint").dataset.value,critical:byId("critical").dataset.value,
        met:byId("decision").dataset.met,
        cells:rows.map(row=>Array.from(row.querySelectorAll("td"),cell=>cell.dataset.value)),
        metRows:rows.map(row=>Array.from(row.querySelectorAll("td[data-met]"),cell=>cell.dataset.met)),
        orders:Array.from(document.querySelectorAll(".lineup"),line=>({
          seq:line.dataset.seq,ok:line.dataset.ready,mass:line.dataset.value,
          included:Array.from(line.querySelectorAll(".in"),x=>Number(x.textContent))
        }))
      };
    },ids);
    assert.equal(screen.q,ref.q);
    assert.equal(screen.critical,ref.critical);
    assert.equal(screen.current,m);
    assert.equal(screen.selected,String(m));
    assert.equal(screen.orderStage,String(m));
    assert.deepEqual(screen.minima,ref.minima.map(x=>x<0?"none":String(x)));
    assert.deepEqual(screen.requirements,ref.requirements);
    assert.deepEqual(screen.summary,ref.rows[m].slice(0,4));
    assert.deepEqual(screen.range,ref.rows[m].slice(4,6));
    assert.equal(screen.met,String(ref.rows[m][8]));
    assert.deepEqual(screen.cells,ref.rows.map(r=>r.slice(0,4)));
    assert.deepEqual(screen.metRows,ref.rows.map(r=>r.slice(8).map(String)));
    assert.deepEqual(screen.orders,allOrders.map((order,i)=>({
      seq:order.join(","),ok:String(weightedPlans[m][i].ready),
      mass:canonical(BigInt(input.weights[extras.indexOf(order[0])]),6n*sum(input.weights.map(BigInt))),
      included:order.slice(0,m)
    })));
  };
  const checkLanguage=async lang=>{
    const data=await page.evaluate(()=>({
      lang:document.documentElement.lang,title:document.title,
      pressed:document.querySelector(".lang [aria-pressed=true]").id,
      href:document.querySelector("#back").href,
      article:document.querySelector("#article").href,
      spoken:document.querySelector("#spoken").textContent,
      labels:[...document.querySelectorAll("input,select")].every(el=>el.labels.length>0),
      named:[...document.querySelectorAll("button")].every(el=>
        el.textContent.trim()||el.getAttribute("aria-label")),
      translations:[...document.querySelectorAll("[data-en]")].every(el=>
        document.documentElement.lang==="en"?el.textContent===el.dataset.en:el.textContent!==el.dataset.en),
      unique:[...document.querySelectorAll("[id]")].length===new Set([...document.querySelectorAll("[id]")].map(el=>el.id)).size,
      refs:[...document.querySelectorAll("[aria-labelledby],[aria-describedby]")].every(el=>
        ["aria-labelledby","aria-describedby"].every(key=>
          !el.hasAttribute(key)||el.getAttribute(key).split(" ").every(id=>document.getElementById(id))))
    }));
    assert.equal(data.lang,lang);
    assert.equal(data.pressed,lang);
    assert.match(data.title,lang==="en"?/signer order/:/署名者を増やす順序/);
    assert.match(data.spoken,lang==="en"?/Availability/:/可用性/);
    assert.equal(data.href,index+"?lang="+lang+"#try");
    assert.equal(data.article,new URL("read-"+lang+".html#sec-probability",file).href);
    assert(data.labels&&data.named&&data.unique&&data.refs&&data.translations,JSON.stringify(data));
  };
  async function proofOfLayout(width,scheme){
    await page.setViewportSize({width,height:820});
    await page.emulateMedia({colorScheme:scheme});
    await page.waitForFunction(()=>{
      const chart=document.querySelector("#chart");
      return chart.clientWidth===chart.viewBox.baseVal.width&&chart.querySelectorAll("circle").length===5;
    },undefined,{timeout:6000});
    const check=await page.evaluate(()=>{
      const visible=[...document.querySelectorAll("button,input,select,.panel,.metrics,.order,td,#dependency,.mini")];
      const chart=document.getElementById("chart");
      return {
        overflow:document.documentElement.scrollWidth-window.innerWidth,
        clipped:visible.filter(el=>{
          const r=el.getBoundingClientRect();
          return r.left< -1||r.right>window.innerWidth+1;
        }).map(el=>el.id||el.tagName),
        chartLabels:[...chart.querySelectorAll("text")].every(label=>{
          const box=label.getBoundingClientRect(),container=chart.getBoundingClientRect();
          return box.left>=container.left-2&&box.right<=container.right+2&&box.top>=container.top-2&&box.bottom<=container.bottom+2;
        }),
        theme:getComputedStyle(document.documentElement).colorScheme
      };
    });
    assert(check.overflow<=1,"Horizontal overflow at "+width+"px");
    assert.deepEqual(check.clipped,[],"Clipped controls at "+width+"px");
    assert(check.chartLabels,"Clipped chart label at "+width+"px");
    assert.equal(check.theme,scheme);
  }
  try{
    await page.goto(file);
    await checkLanguage("ja");
    await checkScreen(defaults,1);
    assert.equal(await text("A"),"99.792%");
    assert.equal(await text("R"),"80%");
    assert.equal(await text("uniformA"),"99.495%");
    assert.equal(await text("bounds"),"[99%, 99.99%]");
    assert.deepEqual(await Promise.all(ids.map(text)),["1","2","3","3"]);
    assert.equal(await text("needProduct"),"25/33 (≈75.758%)");
    assert.equal(await text("needWorst"),"1247/1250 (99.76%)");
    assert.match(await text("ceiling"),/0\.25%/);
    for(const lang of ["en","ja"]){
      await page.goto(file+"?case=probability&lang="+lang);
      await checkLanguage(lang);
      await checkScreen(defaults,1);
      await click("#requirements summary");
      assert(await page.locator("#thresholds").isVisible());
      assert.equal(await page.locator("#thresholds code:visible").count(),2);
      assert.match(await text("ceiling"),/0\.25%/);
      await click("#article");
      await page.waitForURL(new URL("read-"+lang+".html#sec-probability",file).href);
      assert.equal(await page.locator("#sec-probability").count(),1);
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
      await page.goto(file+"?case=probability&lang="+lang);
      await click("#dependency a");
      assert.equal(new URL(page.url()).hash,"#method");
      await click("#exact summary");
      assert(await page.locator("#fractions").isVisible());
      const raw=await page.locator("#fractions dd").allTextContents();
      assert.deepEqual(raw.slice(-8),reference(defaults).rows[1].slice(0,8));
      await click("#back");
      await page.waitForURL(index+"?lang="+lang+"#try");
      assert.equal(await page.locator("html").getAttribute("lang"),lang);
      assert(await page.locator("#try").isVisible());
      await page.goto(file+"?lang="+lang);
      await click("#requirements summary");
      for(const width of [320,360,390,470,540,768,866,1024,1280,1440]){
        await proofOfLayout(width,width%3===0?"dark":"light");
      }
    }

    await page.setViewportSize({width:1080,height:860});
    await click("#en");
    await checkLanguage("en");
    for(const m of stages){
      await click('[data-m="'+m+'"]');
      await checkScreen(defaults,m);
    }
    await click('#readout [data-stage="2"] button');
    await checkScreen(defaults,2);
    await page.locator("#orderStage").selectOption("3");
    await checkScreen(defaults,3);
    await page.locator("#orderStage").selectOption("2");
    await page.locator('[data-m="2"]').press("ArrowLeft");
    await checkScreen(defaults,1);
    await page.locator('[data-m="1"]').press("End");
    await checkScreen(defaults,4);
    await page.locator('[data-m="4"]').press("Home");
    await checkScreen(defaults,0);
    await page.locator('[data-m="0"]').press("ArrowRight");
    await checkScreen(defaults,1);

    await click("#uniform");
    await checkScreen({...defaults,weights:["1","1","1","1"]},1);
    await click("#weighted");
    await checkScreen(defaults,1);
    await click("#shared");
    await checkScreen({...defaults,c:"100"},1);
    assert.equal(await page.locator("#thresholds code:visible").count(),0);
    assert.equal(await text("needProduct"),"Unreachable");
    assert.deepEqual(await Promise.all(ids.map(text)),Array(4).fill("Unreachable"));
    assert.equal(await text("A"),"99%");
    await click("#ja");
    await checkLanguage("ja");
    await checkScreen({...defaults,c:"100"},1);
    assert.deepEqual(await Promise.all(ids.map(text)),Array(4).fill("達成不可"));
    await click("#independent");
    for(const p of ["0.25","0.25000000000000001","5","5.00000000000000001"]){
      await fill("p",p);
      await checkScreen({...defaults,p},1);
      const form=p==="0.25"||p==="5.00000000000000001"?0:2;
      assert.equal(await page.locator("#thresholds code:visible").count(),form);
    }
    await fill("p","1");
    for(const goal of ["0","99","99.495","99.75","99.792","99.7920000000000001",
      "99.825","99.924","99.99","99.99000000000000001","100"]){
      await fill("goal",goal);
      await checkScreen({...defaults,goal},1);
    }
    // A sub-display-unit change can reverse a decision, even if both
    // displays round to the same value.
    await fill("goal","99.792");
    assert.equal(await text("minimum"),"1");
    await fill("goal","99.7920000000000001");
    assert.equal(await text("minimum"),"2");
    await click("#reset");
    await checkScreen(defaults,1);
    for(const [p,c,goal] of [["0","100","100"],["100","0","0"],["100","100","1"],
      ["0.0001","12.5","99.9999"],["0.00000000000000001","0","100"],
      ["99,9","20,125","0,1"],["50","50","50.01"]]){
      await fill("p",p);await fill("c",c);await fill("goal",goal);
      await checkScreen({weights:defaults.weights,p,c,goal},1);
      if(p==="0.00000000000000001"){
        assert.equal(await text("A"),">99.99999%");
        assert.equal(await text("minimum"),"達成不可");
      }
    }
    await click("#reset");
    for(const weights of [["0","0","1","0"],["0","97","0","0"],
      ["9007199254740993","8","9007199254740992","9"],["7","11","19","1"]]){
      for(const [i,x] of extras.entries())await fill("w"+x,weights[i]);
      await checkScreen({...defaults,weights},1);
      await proofOfLayout(320,"dark");
    }

    // Invalid values must not leave a previous outcome on the screen.
    for(const [id,value] of [["w2","-1"],["w3","0.5"],["w5","1e4"],["w6",""],
      ["goal","100.000001"],["goal",""],["p","-1"],["c","101"],["c","."],["p","1.2.3"]]){
      await fill(id,value);
      assert(await page.locator("#errors").isVisible());
      assert.equal(await page.locator("#"+id).getAttribute("aria-invalid"),"true");
      assert.equal(await text("A"),"—");
      assert.equal(await text("minimum"),"—");
      assert.equal(await text("needWorst"),"—");
      assert.equal(await page.locator("#chart circle").count(),0);
      await click("#reset");
      await checkScreen(defaults,1);
    }
    for(const x of extras)await fill("w"+x,0);
    assert(await page.locator("#weightError").isVisible());
    assert.equal(await text("lowerMinimum"),"—");
    await click("#uniform");
    assert(await page.locator("#errors").isHidden());
    await click("#reset");
    await checkScreen(defaults,1);

    // Cross product of small weight vectors plus an exact-integer stress
    // case. Each input checks all five m values and both order distributions.
    const weightsList=[];
    for(const i of [0,1,2])for(const j of [0,1,2])
      for(const k of [0,1,2])for(const l of [0,1,2]){
        if(i+j+k+l)weightsList.push([i,j,k,l].map(String));
      }
    weightsList.push(defaults.weights,["1","123456789012345678901","13","1"]);
    const grid=[];
    for(const weights of weightsList)
      for(const [p,c] of [["0","0"],["1","0"],["1","100"],["0.0009","20.32"],
        ["23.45","33.33"],["50","0"],["99.99999","50"],["100","100"]])
        for(const goal of ["0","50.01","99.75","100"])grid.push({weights,p,c,goal});
    const values=await page.evaluate(inputs=>inputs.map(({weights,p,c,goal})=>{
      const z=calculate(weights.map(BigInt),percent(p),percent(c),percent(goal));
      return {
        requirements:[z.requirements.product,z.requirements.worst,z.requirements.cap]
          .map(r=>r?exact(r):"none"),
        minima:[z.minimum,z.uniformMinimum,z.lowerMinimum,z.uniformLowerMinimum],
        q:exact(z.q),critical:exact(z.critical),
        rows:z.rows.map(row=>[...[row.R,row.uniformR,row.A,row.uniformA,
          row.lower,row.upper,row.uniformLower,row.uniformUpper].map(exact),
          row.meets,row.uniformMeets])
      };
    }),grid);
    for(const [i,input] of grid.entries())assert.deepEqual(values[i],reference(input),JSON.stringify(input));
    assert.deepEqual(issues,[]);
    console.log(grid.length+" probability inputs × 5 stages matched explicit placements, losses, both dependence extrema and inverse readiness thresholds. Bilingual UI and offline navigation passed.");
  } finally {
    await browser.close();
  }
}
main().catch(error=>{console.error(error);process.exitCode=1});
