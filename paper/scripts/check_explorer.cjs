/* Optional end-to-end checks. Run after make -C paper proof.
   Requires playwright-core, Chrome or CHROME_BIN and the Lean toolchain. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const os=require("node:os");
const path=require("node:path");
const {execFileSync}=require("node:child_process");
const {pathToFileURL}=require("node:url");
const {chromium}=require("playwright-core");
const paper=path.resolve(__dirname,"..");
const read=filename=>fs.readFileSync(path.join(paper,"data",filename),"utf8");
const records=filename=>read(filename).trimEnd().split("\n").slice(1).map(row=>row.split(",").map(v=>v===""?null:Number(v)));

function replay(plans,dir) {
  const file=path.join(dir,"exported.json");
  fs.writeFileSync(file,JSON.stringify(plans));
  const root=path.dirname(paper);
  const env={...process.env,LEAN_PATH:[path.join(paper,"build"),process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)};
  const output=execFileSync("lake",["env","lean","-DwarningAsError=true","--run","paper/CheckPlan.lean",file],
    {cwd:root,env,encoding:"utf8",maxBuffer:8*1024*1024});
  const results=JSON.parse(output);
  assert.equal(results.length,plans.length);
  for(const [i,r] of results.entries()){
    assert.equal(r.accepted,true);
    assert.equal(r.optimal,true,"Suboptimal "+JSON.stringify(plans[i]));
    assert.equal(r.lastSwitch,Math.max(...plans[i].sites.map(s=>s.switchAt)));
  }
}

async function test() {
  const tmp=fs.mkdtempSync(path.join(os.tmpdir(),"window-plans-"));
  const browser=await chromium.launch(process.env.CHROME_BIN?
    {executablePath:process.env.CHROME_BIN}:{channel:"chrome"});
  try {
    const p=await browser.newPage({acceptDownloads:true});
    const issues=[],exports=[];
    p.on("pageerror",e=>issues.push(e.message));
    p.on("console",m=>{if (m.type()==="error") issues.push(m.text())});
    await p.route(/^https?:/,route=>{issues.push("Network request");return route.abort()});
    await p.goto(pathToFileURL(path.join(paper,"explorer.html")).href);
    const value=()=>p.evaluate(()=>selected?.current?.times);
    const click=sel=>p.locator(sel).click();
    const fill=(sel,n)=>p.locator(sel).fill(String(n));
    const pass=async yes=>assert.equal(await p.isEnabled("#download"),yes);
    async function download(id){
      const [file]=await Promise.all([p.waitForEvent("download"),click(id)]);
      const text=fs.readFileSync(await file.path(),"utf8");
      await file.delete();
      return text;
    }
    async function capture(){
      // Exercise the actual download once, then avoid browser throttling of
      // bursts of automatic downloads. Reuse the exact serialization path.
      const doc=exports.length ? await p.evaluate(()=>toPlan(selected.p,selected.current)) :
        JSON.parse(await download("#download"));
      exports.push(doc);
      return doc;
    }
    const select=async name=>click('[data-preset="'+name+'"]');
    assert.deepEqual(await value(),[0,0,1,3]);
    assert.deepEqual(await capture(),JSON.parse(read("star.json")));
    const csv=await download("#csv");
    assert.deepEqual(csv.trim().split(/\r?\n/).slice(1).map(r=>Number(r.split(",")[14])),[4,3,2,2]);
    await click('[data-k="1"]');await pass(false);
    await click('[data-k="3"]');assert.deepEqual(await value(),[0,0,0,2]);await capture();
    await fill("#extra",2412);await pass(false);
    await fill("#extra",2411);await pass(true);await capture();
    await fill("#extra",-1);await pass(false);
    assert.equal(await p.isEnabled("#csv"),false);
    await select("cycle");await pass(false);
    assert.deepEqual(await p.evaluate(()=>selected.plan.cycle),{path:[0,1,2,0],gap:3});
    await click('[data-link="8"]');await pass(true);await capture();
    await select("overlap");assert.deepEqual(await value(),[0,0,0]);await capture();
    await p.selectOption("#visibility","partial");await pass(false);
    await fill("#extra",1657);await pass(false);
    await fill("#extra",1656);await pass(true);await capture();
    await select("line");assert.deepEqual(await value(),[0,2,4]);await capture();
    await p.selectOption("#policy","bridge-first");
    await fill("#extra",1656);await p.selectOption("#k","3");
    assert.deepEqual(await value(),[0,0,0]);await capture();
    await fill("#extra",1657);assert.deepEqual(await value(),[0,2,4]);await capture();
    await select("provision");await pass(true);
    assert.deepEqual(await capture(),JSON.parse(read("bridge.json")));
    assert.equal(await p.locator('#diagram .paired').count(),1);
    assert.deepEqual(await p.evaluate(()=>coverage(config()).rows.map(r=>[r.count,r.arbitrary])),[[1,3],[3,4]]);
    await click('[data-pair="0"]');await pass(false);
    await click('[data-pair="1"]');await pass(false);
    await click('[data-place="7"]');await pass(true);
    assert.deepEqual((await capture()).pairedSenders,[64496,64497,64498]);
    await fill("#extra",1657);await pass(false);
    await fill("#extra",1656);await pass(true);
    await click('[data-pair="0"]');await pass(true);await capture();
    await select("ml");await pass(true);await capture();
    await p.selectOption("#limit","4096");await pass(false);
    await select("star");
    await click("#network details summary");
    await fill('[data-edge="3"]',3);await pass(true);await capture();
    await fill('[data-edge="3"]',4);await pass(false);
    await fill("#deadline",5);await pass(true);await capture();
    await click("#windowsBox details summary");
    await fill('[data-site="3"][data-field="1"]',3);await pass(false);
    assert.deepEqual(await p.evaluate(()=>[selected.plan.late,selected.plan.earliest]),[3,4]);
    await fill('[data-site="3"][data-field="1"]',5);
    await fill('[data-site="0"][data-field="0"]',1);await pass(true);await capture();
    await click("#empty");await pass(true);await capture();
    await select("star");await fill("#hops",1);await fill("#extra",0);
    for(const name of await p.evaluate(()=>Object.keys(profiles))){
      await p.selectOption("#profile",name);
      await pass(true);
      await capture();
    }
    // Saved files use the CLI schema. Re-open through the file picker and
    // check the proposed times separately from the planner's own schedule.
    async function openDoc(doc,rejection=""){
      await p.evaluate(()=>{window.previousFile=saved;fileMessage("")});
      await p.setInputFiles("#planFile",{name:"test.json",mimeType:"application/json",
        buffer:Buffer.from(typeof doc==="string"?doc:JSON.stringify(doc))});
      await p.waitForFunction(()=>saved!==window.previousFile||!!fileIssue);
      assert.equal(await p.evaluate(()=>fileIssue),rejection);
      if(rejection)assert.equal(await p.evaluate(()=>saved===window.previousFile),true);
      else await p.waitForSelector("#comparison");
    }
    const result=()=>p.getAttribute("#comparison","data-result");
    const roundtrip=async doc=>{
      await openDoc(doc);
      assert.equal(await result(),"optimal");
      const output=await p.evaluate(()=>toPlan(selected.p,selected.current));
      assert.deepEqual(output,doc);
    };
    for (const doc of exports)await roundtrip(doc);
    const star=JSON.parse(read("star.json")), bridge=JSON.parse(read("bridge.json"));
    await openDoc(star);
    await click('[data-k="3"]');assert.equal(await result(),"slower");
    await click('[data-k="1"]');assert.equal(await result(),"invalid");
    await click("#restore");assert.equal(await result(),"optimal");
    await fill("#delay",3);assert.equal(await result(),"invalid");
    await fill("#delay",-1);assert.equal(await result(),"pending");
    await click("#restore");assert.equal(await result(),"optimal");
    await p.selectOption("#n","3");assert.equal(await result(),"pending");
    await click("#restore");assert.deepEqual(await value(),[0,0,1,3]);
    const shifted=structuredClone(star);
    shifted.sites[3].switchAt=2;
    await openDoc(shifted);
    assert.equal(await result(),"invalid");await pass(true);
    assert.deepEqual(JSON.parse(await download("#download")),star);
    const slow={...star,capacity:3};
    await openDoc(slow);assert.equal(await result(),"slower");
    assert.deepEqual(await value(),[0,0,0,2]);
    const external=structuredClone(bridge), ids=[4294967294,1,230,2841021374];
    for(const entry of external.sites)entry.id=ids[entry.id-64496];
    for(const link of external.feeds){
      link.source=ids[link.source-64496];link.receiver=ids[link.receiver-64496];
    }
    external.pairedSenders=[ids[0]];
    await roundtrip(external);await capture();
    await p.selectOption("#n","3");await click("#restore");
    assert.deepEqual(await p.evaluate(()=>config().ids),ids);
    await openDoc(star);
    await fill('[data-site="0"][data-field="1"]',7);
    await fill('[data-edge="3"]',2);
    const clipped=await capture();
    assert.deepEqual(clipped.editor,{deadline:3,delay:2,latest:[7,null,null,null],delays:[2,null,null]});
    await roundtrip(clipped);
    await fill("#deadline",9);await fill("#delay",1);
    assert.deepEqual(await p.evaluate(()=>[config().due[0],...config().feeds.map(f=>f[2])]),[7,2,1,1]);
    const stale=structuredClone(clipped);stale.editor.delays[1]=90;
    await openDoc(stale);
    assert.deepEqual(await p.evaluate(()=>toPlan(selected.p,selected.current)),star);
    for(const [doc,code] of [
      ["{","read"],[" ".repeat(65537),"size"],[[star],"format"],[{...star,profile:"constructor"},"format"],
      [{...star,sites:star.sites.slice(0,2)},"scope"],[{...star,sites:Array(3).fill(star.sites[0])},"sites"],
      [{...star,capacity:5},"limits"],[{...star,extra:-1},"limits"],[{...star,pairedSenders:[]},"senders"],
      [{...star,feeds:[star.feeds[0],star.feeds[0]]},"feeds"],
      [{...star,feeds:[{source:64496,receiver:64496,delay:0}]},"feeds"],
      [{...star,feeds:[{source:64496,receiver:1,delay:0}]},"feeds"]
    ]) {
      await openDoc(doc,code);
      assert.deepEqual(await p.evaluate(()=>toPlan(selected.p,selected.current)),star);
    }
    await select("star");
    assert.equal(await p.isVisible("#comparison"),false);
    assert.equal(await p.isVisible("#importError"),false);
    for(const width of [320,375,768,820,821,980,1280,1500]){
      await p.setViewportSize({width,height:860});
      for(const lang of ["en","ja"]){
        await click("#"+lang);
        await select("star");
        assert.equal(await p.locator("html").getAttribute("lang"),lang);
        await openDoc(external);
        await fill("#extra",1657);
        assert.equal(await result(),"invalid");
        assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth),width);
        await click("#restore");assert.equal(await result(),"optimal");
        for(const name of ["star","overlap","line","cycle","provision","ml"]){
          await select(name);
          const dims=await p.evaluate(()=>[document.documentElement.scrollWidth,innerWidth]);
          assert.equal(dims[0],dims[1],lang+" "+name+" overflows at "+width);
        }
      }
    }
    const expected=records("rollouts.csv"), timed=records("deadlines.csv"), prov=records("provisioning.csv");
    assert.equal(expected.length,4096);
    const verdict=await p.evaluate(({expected,timed,prov})=>{
      const pairs=range(4).flatMap(i=>range(4).filter(j=>i!==j).map(j=>[i,j]));
      const base={...config(),...defaults,n:4,r:[0,0,0,0],due:[6,6,6,6],deadline:6,k:4};
      let tested=0;
      for(let m=0;m<4096;m++){
        const edges=pairs.filter((_,i)=>m & (1<<i));
        const p={...base,feeds:edges.map(([x,y])=>[x,y,0])};
        for (const [policy,col] of [["paired",2],["sender-first",4]]){
          const atomic=bestPlans({...p,policy,visibility:"atomic"}).scores.findIndex(Boolean)+1;
          const partial=!!bestPlans({...p,policy,visibility:"partial"}).scores[3];
          if(atomic!==expected[m][col]||Number(partial)!==expected[m][col+1])
            throw Error("Static mismatch at "+m);
          tested++;
        }
        const compare=coverage({...p,extra:1656,policy:"bridge-first",visibility:"partial",k:1});
        for(const [z,flags] of compare.byLoss.entries()){
          const bits=flags.reduce((a,b,i)=>a+(b?1<<i:0),0);
          const {count,arbitrary}=compare.rows[z];
          if(bits!==prov[m][2+z]||count!==prov[m][4+2*z]||arbitrary!==prov[m][5+2*z])
            throw Error("Placement mismatch at "+m+" z="+z);
          tested+=flags.length;
        }
        const opt=bestPlans({...p,feeds:edges.map(([x,y])=>[x,y,2])});
        for(const [i,s] of opt.scores.entries()){
          if((s?.last??null)!==timed[m][i+2]) throw Error("Deadline mismatch at "+m+" k="+(i+1));
          tested++;
        }
      }
      return tested;
    },{expected,timed,prov});
    assert.equal(verdict,24576+131072);
    await p.goto(pathToFileURL(path.join(paper,"explorer.html")).href+"?lang=en&case=provision");
    assert.equal(await p.getAttribute("html","lang"),"en");
    assert.deepEqual(await value(),[2,0,1,3]);
    assert.deepEqual(issues,[]);
    replay(exports,tmp);
    console.log("Offline UI passed in both languages at 8 widths, 8,192 policy pairs, 16,384 deadlines, 131,072 placement cases and "+exports.length+" Lean-checked optimal plans.");
  } finally{
    await browser.close();
    fs.rmSync(tmp,{recursive:true,force:true});
  }
}
test().catch(e=>{console.error(e);process.exitCode=1});
