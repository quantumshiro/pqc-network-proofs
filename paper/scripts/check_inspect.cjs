/* The browser is a separate implementation. Exercise the actual file picker,
   editing and downloads, then compare the decisions with the Lean CLI. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs"),os=require("node:os"),path=require("node:path");
const {spawnSync}=require("node:child_process");
const {pathToFileURL}=require("node:url");
const {chromium}=require("playwright-core");
const paper=path.resolve(__dirname,"..");
const read=name=>JSON.parse(fs.readFileSync(path.join(paper,"data",name+".json"),"utf8"));

function compare(snapshots,dir){
  const file=path.join(dir,"inspect plans.json");
  fs.writeFileSync(file,JSON.stringify(snapshots.map(r=>r.p)));
  const env={...process.env,LEAN_PATH:[path.join(paper,"build"),process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)};
  const result=spawnSync("lake",["env","lean","-DwarningAsError=true","--run","paper/CheckPlan.lean",file],
    {cwd:path.dirname(paper),env,encoding:"utf8",maxBuffer:4*1024*1024});
  assert.equal(result.status,1,result.stderr||result.stdout.substring(0,400));
  const got=JSON.parse(result.stdout);
  assert.equal(got.length,snapshots.length);
  let tight=0,unresolved=0,failed=0;
  for(const [i,v] of got.entries()){
    const expected=snapshots[i];
    const actual={accepted:v.accepted,finish:v.lastSwitch,lower:v.lowerBound,grouped:v.groupedBound,witness:v.intervalWitness,
      issue:v.firstIssue?.kind??null,bytes:[v.beforeBytes,v.afterBytes,v.pairedBytes]};
    assert.deepEqual(actual,expected.output,"Case "+i+", "+JSON.stringify(actual)+" vs "+JSON.stringify(expected.output));
    if(!v.accepted)failed++;
    else if(v.lastSwitch===v.lowerBound){assert.equal(v.optimal,true);tight++}
    else if(expected.p.sites.length>4){assert.equal(v.optimal,null);unresolved++}
  }
  assert(tight>0&&unresolved>0&&failed>0);
  console.log(got.length+" schedules agree with Lean on acceptance, first issue, finish, both bounds, interval witness and sizes.");
}

// Deterministic control cases cover asymmetric feeds, self feeds, isolated
// sites, tied times, different delay bounds and unused pairing permissions.
function scenarios(profiles) {
  let seed=997;
  const rand=n=>{seed=(1664525*seed+1013904223)>>>0;return seed%n};
  const samples=[];
  for(let i=0;i<150;i++){
    const base=read("star"),n=5+rand(10),good=i%3===0;
    const ids=Array.from({length:n},(_,j)=>j===0?4294967294:1300+j*3);
    const sites=ids.map((id,j)=>({id,earliest:good?rand(2):rand(5),latest:good?3*n+2:rand(20),switchAt:good?3*j+1:rand(18)}));
    const feeds=[];
    for(let x=0;x<n;x++)for(let y=0;y<n;y++){
      if((!good||x<y)&&rand(4)===1)feeds.push({source:ids[x],receiver:ids[y],delay:rand(good?4:10)});
    }
    const policy=good?["sender-first","bridge-first"][rand(2)]:["sender-first","bridge-first","paired"][rand(3)];
    samples.push({...base,capacity:good?1+rand(n):rand(n+1),visibility:i%2?"partial":"atomic",sites,feeds,policy,
      profile:profiles[i%profiles.length],hops:good?1:1+rand(9),extended:good||i%9!==4,extra:[0,1656,1657,2411,2412][i%5],
      ...(policy==="bridge-first"?{pairedSenders:ids.filter(()=>rand(3)>0)}:{})});
  }
  const b=read("star");
  samples.push({...b,feeds:[],extra:1e9,hops:1e6},
    {...b,feeds:[{source:64497,receiver:64497,delay:1}]},
    {...b,feeds:[{source:64497,receiver:64497,delay:0}]},
    {...b,policy:"paired",capacity:4},
    {...b,visibility:"atomic",capacity:0});
  return samples;
}

async function main(){
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),"pqc-inspect-"));
  const browser=await chromium.launch(process.env.CHROME_BIN?
    {executablePath:process.env.CHROME_BIN}:{channel:"chrome"});
  try{
    const p=await browser.newPage({acceptDownloads:true});
    const url=pathToFileURL(path.join(paper,"inspect.html")).href;
    const issues=[],snapshots=[];
    p.on("pageerror",e=>issues.push(e.message));
    p.on("console",e=>{if(e.type()==="error")issues.push(e.text())});
    await p.route(/^https?:/,route=>{issues.push("Unexpected network request");return route.abort()});
    await p.goto(url);
    const click=sel=>p.locator(sel).click();
    const preset=id=>click('[data-case="'+id+'"]');
    const capture=async()=>snapshots.push(await p.evaluate(()=>({p:plan,output:{accepted:!result.issues.length,
      finish:result.finish,lower:result.lower,grouped:result.grouped,witness:result.witness,issue:result.issues[0]?.kind??null,bytes:result.bytes}})));
    const state=()=>p.evaluate(()=>[result.status,result.lower,result.finish]);
    const downloaded=async selector=>{
      const [file]=await Promise.all([p.waitForEvent("download"),click(selector)]);
      const data=fs.readFileSync(await file.path(),"utf8");
      await file.delete();
      return data;
    };
    async function open(doc,code=""){
      await p.evaluate(()=>{window.previous=plan;setError("")});
      await p.setInputFiles("#file",{name:"saved.json",mimeType:"application/json",
        buffer:Buffer.from(typeof doc==="string"?doc:JSON.stringify(doc))});
      await p.waitForFunction(()=>plan!==window.previous||errorCode);
      assert.equal(await p.evaluate(()=>errorCode),code);
      assert.equal(await p.evaluate(()=>window.previous===plan),!!code);
    }
    async function changeTime(id,t){
      await click('[data-edit="'+id+'"]');
      assert.equal(await p.isEnabled("#save"),false);
      await p.locator("#newTime").fill(String(t));
      await click("#amend button[type=submit]");
      assert.equal(await p.isEnabled("#save"),true);
    }
    assert.deepEqual(await state(),["tight",3,3]);await capture();
    assert.deepEqual(JSON.parse(await downloaded("#save")),read("contention"));
    await click("#band");
    assert.deepEqual(await p.locator("#rows th").allTextContents(),["1","3","4"]);
    await click("#band");
    await p.locator("#capacity").fill("3");
    assert.equal(await p.isEnabled("#save"),false);
    await click("#apply");await changeTime(4,0);await changeTime(5,2);
    assert.deepEqual(await state(),["tight",2,2]);await capture();
    await click("#restore");assert.deepEqual(await state(),["tight",3,3]);
    await preset("late");assert.deepEqual(await state(),["failed",3,2]);await capture();
    await click("#only");assert.equal(await p.locator("#rows tr").count(),2);
    await changeTime(4,3);assert.deepEqual(await state(),["tight",3,3]);await capture();
    await preset("forest");assert.deepEqual(await state(),["tight",17,17]);await capture();
    assert.deepEqual(await p.evaluate(()=>result.witness),{start:0,tail:9,count:9,bound:17});
    await preset("barriers");assert.deepEqual(await state(),["unknown",3,4]);await capture();
    assert.deepEqual(JSON.parse(await downloaded("#save")),read("barriers"));
    await changeTime(6,2);await changeTime(8,3);
    assert.deepEqual(await state(),["failed",3,3]);await capture();
    assert.equal(await p.evaluate(()=>result.issues[0].kind),"delay");
    await preset("line");assert.deepEqual(await state(),["tight",4999,4999]);await capture();
    await click("#next");assert.equal(await p.locator("#rows tr th").first().textContent(),"9");
    await click("#prev");
    await p.locator("#query").fill("5000");
    assert.equal(await p.locator("#rows tr").count(),1);
    await changeTime(5000,4998);await capture();
    assert.equal((await state())[0],"failed");
    const csv=(await downloaded("#csv")).trim().split(/\r?\n/);
    assert.equal(csv.length,5001);
    assert.equal(csv[5000],"5000,0,4999,4998,4999,2,1,0,0");
    const saved=JSON.parse(await downloaded("#save"));
    await preset("star");
    await open(saved);assert.equal((await state())[0],"failed");
    await open(read("bridge"));await capture();
    await p.locator("#extra").fill("1657");await click("#apply");await capture();
    await click("#restore");assert.deepEqual(JSON.parse(await downloaded("#save")),read("bridge"));
    const b=read("star");
    for (const [v,code] of [["{","read"],[[b],"format"],[{...b,profile:"__proto__"},"format"],
      [{...b,sites:[]},"size"],[{...b,sites:[b.sites[0],b.sites[0]]},"id"],
      [{...b,feeds:b.feeds.concat(b.feeds)},"duplicate"],[{...b,extra:1e10},"numbers"],
      [{...b,feeds:[{source:2,receiver:3,delay:0}]},"endpoint"],[{...b,pairedSenders:[]},"pairing"]]){
      await open(v,code);
    }
    const dims=[320,360,390,600,810,811,1024,1500];
    for(const width of dims){
      await p.setViewportSize({width,height:840});
      for(const lang of ["ja","en"]){
        await click("#"+lang);
        for(const id of ["forest","late","contention","line","star","barriers"]){
          await preset(id);
          const layout=await p.evaluate(()=>[document.documentElement.scrollWidth,innerWidth,
            document.documentElement.lang,document.body.querySelectorAll("#bars .bin").length]);
          assert.equal(layout[0],layout[1],lang+"/"+id+" at "+width);
          assert.equal(layout[2],lang);
          assert(layout[3]>0&&layout[3]<=72);
        }
      }
    }
    await p.goto(url+"?lang=en&case=line");
    assert.equal(await p.getAttribute("html","lang"),"en");
    assert.deepEqual(await state(),["tight",4999,4999]);
    const docs=scenarios(await p.evaluate(()=>Object.keys(profiles)));
    const extra=await p.evaluate(docs=>docs.map(p=>{
      const r=check(validate(p));
      return {p,output:{accepted:!r.issues.length,finish:r.finish,lower:r.lower,grouped:r.grouped,witness:r.witness,
        issue:r.issues[0]?.kind??null,bytes:r.bytes}};
    }),docs);
    assert.deepEqual(issues,[]);
    compare(snapshots.concat(extra),tmp);
    console.log("Offline inspector passed 6 examples, 2 languages, 8 widths, edits, imports, exports and 9 input errors.");
  }finally{
    await browser.close();fs.rmSync(tmp,{recursive:true,force:true});
  }
}
main().catch(e=>{console.error(e);process.exitCode=1});
