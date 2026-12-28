/* Offline UI regression. Reconstruct one-check laws from the BGPsec
   paths and binary response tables, then raise exact integer ratios
   without using the page's fixed-point interval implementation. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {openBrowser}=require("./browser.cjs");
const root=path.resolve(__dirname,"..");
const file=pathToFileURL(path.join(root,"shared.html")).href;
const data=name=>fs.readFileSync(path.join(root,"data",name),"utf8");
const grid=[1,2,10,24,25,1000,111111];
const ids=["BGPsec","DNSSEC","TLS","QUIC","IKEv2","SSH","SSH-reserve"];
const names={
  ja:["BGPsec","DNSSEC","TLS 1.3","QUIC","IKEv2","SSH・通常","SSH・予備"],
  en:["BGPsec","DNSSEC","TLS 1.3","QUIC","IKEv2","SSH · Initial","SSH · Reserve"]
};
const keys=["x","p0","p1","single","separate","shared","lower","upper"];
const count=d=>d.toLocaleString("en-US");
const tiny="0 < P < 10⁻⁸%";

function bgpLaw(){
  const paths=JSON.parse(data("shares.json"))[2].demands.map(d=>d.paths);
  const local=[...new Set(paths.flat(2))];
  assert.equal(local.length,9);
  const primary=paths[0].find(p=>p.includes(3));
  assert.deepEqual(primary,[3,4]);
  primary.unshift(0);
  const pairs=[[2,3],[1,4],[600,3],[5,7],[6,8]];
  const outages=[[],...local.map(i=>[i]),...pairs];
  function pass(up,z){
    const down=new Set(up?z:[0,...z]);
    return paths.every(choices=>choices.some(p=>p.every(v=>!down.has(v))));
  }
  const successes=[false,true].map(up=>outages.reduce((n,z)=>
    pass(up,z)?n+(z.length?1n:49986n):n,0n));
  assert.deepEqual(successes,[49992n,49995n]);
  return {w0:1n,w1:99n,a:successes[0],b:successes[1],total:50000n};
}

const laws={BGPsec:bgpLaw()};
const inputs=data("responses.csv").trim().split(/\r?\n/);
assert.equal(inputs.shift(),"event,v00,v01,v10,v11,x_pct,y_pct,minimum_pct,product_pct,maximum_pct");
for(const line of inputs){
  const [id,...rest]=line.split(",");
  const [v00,v01,v10,v11,x,y,,single]=rest.map(BigInt);
  assert.deepEqual([x,y],[80n,75n]);
  const a=v00+3n*v01,b=v10+3n*v11;
  assert.equal(5n*(a+4n*b),single);
  laws[id]={w0:1n,w1:4n,a,b,total:4n};
}
assert.deepEqual(Object.keys(laws),ids);

function rate(num,den){
  const round=scale=>(2n*num*scale+den)/(2n*den);
  const grid=10000000000n;
  const n=round(grid);
  const s=(n/100000000n).toString();
  const fraction=String(n%100000000n).padStart(8,"0").replace(/0+$/,"");
  const label=num>0n&&num*grid<den?tiny:
    (num*grid%den?"≈":"")+s+(fraction?"."+fraction:"")+"%";
  return {ticks:Number(round(100000000n)),label,hit:num*400n>=399n*den};
}
const memo=new Map();
function reference(id,size){
  const key=id+"/"+size;
  if(memo.has(key))return memo.get(key);
  const {w0,w1,a,b,total}=laws[id];
  const d=BigInt(size),w=w0+w1,good=w0*a+w1*b,den=w*total;
  const lower=p=>{
    const union=d*(total-p);
    return union<total?total-union:0n;
  };
  const single=rate(good,den);
  const result={
    x:rate(w1,w),p0:rate(a,total),p1:rate(b,total),single,
    separate:rate(good**d,den**d),
    shared:rate(w0*a**d+w1*b**d,w*total**d),
    lower:rate(w0*lower(a)+w1*lower(b),den),upper:single
  };
  if(id==="BGPsec"){
    for(const field of ["separate","shared","lower"])assert.equal(result[field].hit,size<=24);
  }
  memo.set(key,result);
  return result;
}

const csv=data("shared.csv").trim().split(/\r?\n/);
assert.equal(csv.shift(),"event,checks,"+keys.map(k=>k+"_pct_1e6").join(","));
const required=new Set(ids.flatMap(id=>grid.map(d=>id+"/"+d)));
for(const line of csv){
  const [id,d,...ticks]=line.split(",");
  assert(required.delete(id+"/"+d),"unexpected or duplicate record "+line);
  const ref=reference(id,Number(d));
  assert.deepEqual(ticks.map(Number),keys.map(k=>ref[k].ticks),line);
}
assert.equal(required.size,0);
assert.equal(reference("DNSSEC",10).separate.label,"0.01048576%");
assert.equal(reference("DNSSEC",10).shared.label,"≈20.00007629%");
assert.equal(reference("TLS",111111).shared.label,tiny);
assert.equal(reference("TLS",111111).lower.label,"0%");

const widths=[320,345,360,375,390,400,401,475,476,580,625,626,720,760,761,800,900,901,1024,1050,1051,1120,1280,1440];
async function layout(page,width,scheme){
  await page.setViewportSize({width,height:900});
  await page.emulateMedia({colorScheme:scheme});
  const snap=await page.evaluate(()=>{
    const q=selector=>[...document.querySelectorAll(selector)];
    const selectors="input,select,button,.panel,#scores tbody td,#bars,.outcome,.branch,.shortcuts,.limits";
    const cut=q(selectors).filter(el=>{
      const r=el.getBoundingClientRect();
      return r.left< -1||r.right>innerWidth+1||r.height<1||el.scrollWidth>el.clientWidth+2;
    }).map(el=>[el.id||el.className||el.tagName,el.textContent.slice(0,30),el.clientWidth,el.scrollWidth]);
    return {
      cut,overflow:document.documentElement.scrollWidth-innerWidth,
      labels:q("input,select").every(el=>el.labels.length>0),
      named:q("button").every(el=>el.textContent.trim().length>0),
      unique:q("[id]").length===new Set(q("[id]").map(el=>el.id)).size,
      refs:["aria-controls","aria-labelledby","aria-describedby"].every(k=>
        q("["+k+"]").every(e=>e.getAttribute(k).split(" ").every(id=>document.getElementById(id)))),
      translated:q("[data-en]").every(el=>(el.textContent===el.dataset.en)===(document.documentElement.lang==="en")),
      scheme:getComputedStyle(document.documentElement).colorScheme,
      presets:q("#presets button").every(el=>el.clientHeight<=45)
    };
  });
  const info=width+"px "+scheme+" "+JSON.stringify(snap);
  assert.equal(snap.scheme,scheme);
  assert(snap.labels&&snap.named&&snap.refs&&snap.unique&&snap.translated&&snap.presets,info);
  assert(snap.overflow<=1,info);
  assert.deepEqual(snap.cut,[],info);
}

async function screen(page,id,d,lang){
  const state=await page.evaluate(()=>{
    const get=id=>document.getElementById(id);
    const text=id=>get(id).textContent;
    const read=el=>[el.textContent,el.dataset.ticks];
    return {
      lang:document.documentElement.lang,title:document.title,language:document.querySelector(".lang [aria-pressed=true]").id,
      back:get("back").href,article:get("article").href,selected:get("event").value,
      menu:[...get("event").options].map(o=>[o.value,o.textContent]),
      invalid:get("checks").getAttribute("aria-invalid"),error:get("error").hidden,
      disabled:[get("minus").disabled,get("plus").disabled],
      presets:[...get("presets").children].map(el=>[Number(el.dataset.d),el.getAttribute("aria-pressed")]),
      values:["x1","p0","p1","single","separate","shared","lower","upper"].map(k=>read(get(k))),
      x0:text("x0"),size:get("size").hidden?null:[text("asCount"),text("demandCount")],
      goal:get("takeaway").dataset.goal,spoken:text("spoken"),condition:text("conditionTitle"),heading:text("caseTitle"),
      point:get("upper").hidden,marks:["separateBar","sharedBar","rangeBar"].map(k=>get(k).hidden),
      rows:[...get("rows").rows].map(row=>({
        id:row.dataset.event,active:row.dataset.current,pressed:row.querySelector("button").getAttribute("aria-pressed"),
        name:row.querySelector("button span").textContent,goal:row.querySelector("button small").textContent,
        values:[...row.cells].slice(1,4).map(read),interval:row.cells[4].textContent
      })),goalText:text("goal")
    };
  });
  const info=[id,d,lang].join("/");
  assert.equal(state.lang,lang);
  assert.equal(state.language,lang);
  assert.match(state.title,lang==="en"?/share/:/共有/);
  assert.equal(state.back,new URL("index.html?lang="+lang+"#try",file).href);
  assert.equal(state.article,new URL("read-"+lang+".html#sec-shared",file).href);
  assert.equal(state.selected,id);
  assert.deepEqual(state.menu,ids.map((key,i)=>[key,names[lang][i]]));
  assert.equal(state.invalid,String(!d));
  assert.equal(state.error,!!d);
  assert.deepEqual(state.disabled,[!d||d===1,!d||d===111111]);
  assert.deepEqual(state.presets,grid.map(n=>[n,String(n===d)]));
  const ref=reference(id,d||1);
  const output=(value,valid=true)=>valid?[value.label,String(value.ticks)]:["—",""];
  assert.deepEqual(state.values,keys.map((key,i)=>output(ref[key],i<3||!!d)),info);
  assert.equal(state.x0,id==="BGPsec"?"1%":"20%");
  assert.deepEqual(state.size,d&&id==="BGPsec"?[count(9*d+1),count(2*d)]:null);
  assert.equal(state.goal,d&&id==="BGPsec"?(ref.shared.hit?"pass":"miss"):"");
  assert.equal(state.point,!d||ref.lower.ticks===ref.upper.ticks);
  assert.deepEqual(state.marks,[!d,!d,!d]);
  if(d){
    assert(state.spoken.includes(ref.shared.label)&&state.spoken.includes(ref.separate.label),info);
    assert(state.heading.endsWith(count(d)),info);
  }else assert.equal(state.spoken,"");
  const i=ids.indexOf(id);
  assert(state.condition.includes(names[lang][i]));
  assert.equal(state.rows[i].goal,state.goalText);
  assert.equal(state.rows.length,ids.length);
  for(const [j,row] of state.rows.entries()){
    const expected=reference(ids[j],d||1);
    assert.deepEqual([row.id,row.active,row.pressed,row.name],[ids[j],String(i===j),String(i===j),names[lang][j]]);
    assert.deepEqual(row.values,["single","separate","shared"].map(key=>output(expected[key],!!d)),info);
    const {lower,upper}=expected;
    assert.equal(row.interval,!d?"—":lower.ticks===upper.ticks?upper.label:lower.label+" – "+upper.label,info);
  }
}

async function main(){
  const {browser,page,click}=await openBrowser();
  const errors=[];
  page.on("pageerror",error=>errors.push(error.message));
  page.on("console",msg=>{if(msg.type()==="error")errors.push(msg.text())});
  await page.route(/^https?:/,route=>{
    errors.push("Unexpected request "+route.request().url());
    return route.abort();
  });
  const select=id=>page.locator("#event").selectOption(id);
  const fill=val=>page.locator("#checks").fill(String(val));
  const check=(id,d,lang)=>screen(page,id,d,lang);
  try{
    await page.goto(file);
    await check("DNSSEC",10,"ja");
    for(const d of grid){
      await click('[data-d="'+d+'"]');
      for(const id of ids){
        await select(id);
        await check(id,d,"ja");
      }
    }
    for(const [lang,other] of [["en","ja"],["ja","en"]]){
      await page.goto(file+"?case=shared&lang="+lang+"&event=BGPsec&checks=25");
      await check("BGPsec",25,lang);
      for(const d of [24,25,111111]){
        await click('[data-bgp="'+d+'"]');
        await check("BGPsec",d,lang);
      }
      await click("#explain");
      assert(await page.locator("#method").evaluate(el=>el.open));
      for(const [i,width] of widths.entries()){
        const id=ids[i%ids.length],d=[24,111111,10][i%3];
        await select(id);
        await fill(d);
        await check(id,d,lang);
        await layout(page,width,i%2?"light":"dark");
      }
      await layout(page,320,"light");
      for(const id of ids){
        await click('[data-event="'+id+'"] button');
        await check(id,10,lang);
        assert(await page.locator("#results").evaluate(el=>el.getBoundingClientRect().top<40));
      }
      await click("#"+other);
      await check("SSH-reserve",10,other);
      await click("#reset");
      await check("DNSSEC",10,other);
      await page.setViewportSize({width:1140,height:900});
    }

    await page.goto(file+"?event=BGPsec&checks=111,111&lang=en");
    await check("BGPsec",111111,"en");
    await click("#minus");
    await check("BGPsec",111110,"en");
    await page.locator("#checks").press("ArrowUp");
    await check("BGPsec",111111,"en");
    await fill("１");
    await page.locator("#checks").press("ArrowDown");
    await check("BGPsec",1,"en");
    await click("#plus");
    await check("BGPsec",2,"en");
    for(const val of ["","0","-1","1.5","3e1","111112","12,34","1234567","  ","three"]){
      await fill(val);
      await check("BGPsec",null,"en");
    }
    await click('[data-d="25"]');
    await check("BGPsec",25,"en");
    await fill("１１１，１１１");
    await check("BGPsec",111111,"en");
    await page.goto(file+"?event=unknown&checks=0&lang=no");
    await check("DNSSEC",10,"ja");

    // Exercise exact decimal cutovers, vanishing lower bounds and the
    // very small but positive powers that round to zero in the CSV.
    const sizes=[3,4,5,7,8,9,11,13,17,23,26,27,32,40,45,46,47,53,55,64,80,81,128,
      225,448,449,512,999,6249,6250,6251,9999,10000,10001,81920];
    for(const d of sizes){
      await fill(d);
      await check("DNSSEC",d,"ja");
    }
    assert.deepEqual(errors,[]);
    console.log("Verified "+csv.length+" shared.csv rows, "+memo.size+" exact cases, two languages and "+
      widths.length+" viewport widths ("+(process.env.PAPER_BROWSER||"chrome")+").");
  }finally{
    await browser.close();
  }
}
main().catch(error=>{console.error(error);process.exitCode=1});
