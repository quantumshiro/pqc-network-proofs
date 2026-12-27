/* Compare the offline survey's path-mask search against the Lean CLI.
   Tiny families are also checked independently by enumerating actual
   subsets of the signers. No external service is needed. */
"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path");
const {spawnSync}=require("node:child_process");
const {pathToFileURL}=require("node:url");
const {chromium}=require("playwright-core");
const root=path.resolve(__dirname,"../..");
const known=JSON.parse(fs.readFileSync(path.join(root,"examples","known-signers.json"),"utf8"));
const base=JSON.parse(fs.readFileSync(path.join(root,"examples","adoption.json"),"utf8"));

function lean(input,status=0){
  const result=spawnSync("lake",["env","lean","-DwarningAsError=true","--run","Tools/Adoption.lean","json","-"],
    {cwd:root,encoding:"utf8",input:JSON.stringify(input),maxBuffer:32*1024*1024});
  assert.equal(result.status,status,result.stderr||result.stdout?.slice(0,320));
  if(status===0)return JSON.parse(result.stdout);
  assert(result.stderr.length>0);
}
const subset=(xs,mask)=>xs.filter((_,i)=>mask>>i&1);
function enumerate(){
  const ids=[1,2,3],paths=Array.from({length:8},(_,i)=>subset(ids,i));
  const cases=[];
  for(let group=0;group<256;group++){
    const family=subset(paths,group);
    for(let installed=0;installed<8;installed++){
      for(let signers=0;signers<8;signers++){
        if(signers&~installed)continue;
        for(let losses=0;losses<4;losses++){
          const policies=[[4,"pqOnly"],[1,"legacy"]];
          if(installed&1)policies.push([1,"dual"]);
          if((group+signers+losses)%2)policies.push([4,"legacy"]);
          const room=1+paths[installed].length-paths[signers].length;
          for(let m=0;m<=room;m++){
            cases.push({name:"case "+cases.length,population:[1,2,3,4],installed:paths[installed].concat(4),
              signed:paths[signers],verified:[4,4],policies,losses,testAdditional:m,
              demands:[{receiver:4,name:"D",paths:family}]});
          }
        }
      }
    }
  }
  assert.equal(cases.length,256*27*4*3);
  return cases;
}
// Independent reference. Enumerate added identities first and then
// actual outages. Neither the hit recurrence nor cut sizes are used.
function verifyCounts(z,x,suggestion){
  const observed=[...new Set(z.signed)];
  const pool=[...new Set(z.eligibleSigners??z.installed)].filter(v=>!observed.includes(v));
  const works=more=>{
    const active=observed.concat(more);
    for(let mask=0;mask<2**active.length;mask++){
      const lost=subset(active,mask);
      if(lost.length>z.losses)continue;
      if(!z.demands.every(d=>d.paths.some(p=>p.every(v=>active.includes(v)&&!lost.includes(v)))))return false;
    }
    return true;
  };
  let best=null,worst=-1,passing=0,total=0;
  const extra=z.testAdditional??Math.min(1,pool.length);
  for(let mask=0;mask<2**pool.length;mask++){
    const more=subset(pool,mask);
    const ok=works(more);
    if(more.length===extra){total++;if(ok)passing++}
    if(ok)best=best===null?more.length:Math.min(best,more.length);
    else worst=Math.max(worst,more.length);
  }
  assert.equal(x.additionalAny,worst===pool.length?null:worst+1);
  if(x.choiceStatus==="skipped")return;
  assert.deepEqual(x.completions,{extra,total:String(total),passing:String(passing)});
  assert.equal(x.choiceStatus,best===null?"impossible":"exact");
  assert.equal(x.additionalChosen,best);
  if(best===null)assert.equal(suggestion,null);
  else{
    assert.equal(suggestion.length,best);
    assert.equal(new Set(suggestion).size,best);
    assert(suggestion.every(v=>pool.includes(v)));
    assert(works(suggestion));
  }
}
function verifyWitness(z,x,witnesses,direct){
  for(const [j,d] of z.demands.entries()){
    const r=x.demands[j],cut=witnesses[j];
    const active=d.paths.filter(p=>p.every(i=>z.signed.includes(i)));
    const hit=set=>active.every(p=>p.some(id=>set.includes(id)));
    if(cut===null)assert(active.some(p=>p.length===0));
    else{
      assert.equal(cut.length,new Set(cut).size);
      assert.equal(cut.length,r.activeCut);
      assert(cut.every(id=>z.signed.includes(id))&&hit(cut));
    }
    if(direct){
      let size=x.population+1;
      for(let mask=0;mask<2**z.signed.length;mask++){
        const lost=subset(z.signed,mask);
        if(lost.length<size&&hit(lost))size=lost.length;
      }
      assert.equal(size,r.activeCut);
      assert.equal(r.survives,size>z.losses);
    }
  }
}
async function main(){
  const browser=await chromium.launch(process.env.CHROME_BIN?
    {executablePath:process.env.CHROME_BIN}:{channel:"chrome"});
  try{
    const p=await browser.newPage({acceptDownloads:true});
    const url=pathToFileURL(path.join(root,"paper","survey.html")).href;
    const issues=[],checked=[];
    p.on("pageerror",e=>issues.push(e.message));
    p.on("console",e=>{if(e.type()==="error")issues.push(e.text())});
    await p.route(/^https?:/,route=>{issues.push("Unexpected network request");return route.abort()});
    const click=sel=>p.locator(sel).click();
    const choose=i=>click('[data-index="'+i+'"]');
    const preset=id=>click('[data-case="'+id+'"]');
    const input=(selector,text)=>p.locator(selector).fill(String(text));
    const select=(selector,val)=>p.locator(selector).selectOption(String(val));
    const snapshot=()=>p.evaluate(()=>reports.map(({input,out,cutSets,suggestion})=>({input,out,cutSets,suggestion})));
    const grab=async()=>{const rows=await snapshot();checked.push(...rows);return rows.map(r=>r.out)};
    const downloaded=async selector=>{
      const [f]=await Promise.all([p.waitForEvent("download"),click(selector)]);
      const value=JSON.parse(fs.readFileSync(await f.path(),"utf8"));
      await f.delete();return value;
    };
    const open=async(doc,code="")=>{
      await p.evaluate(()=>{window.previous=reports;errors("")});
      await p.setInputFiles("#file",{name:"survey input.json",mimeType:"application/json",
        buffer:Buffer.from(typeof doc==="string"?doc:JSON.stringify(doc))});
      await p.waitForFunction(()=>reports!==window.previous||mainError);
      assert.equal(await p.evaluate(()=>mainError),code);
      assert.equal(await p.evaluate(()=>reports===window.previous),!!code);
    };
    const count=()=>p.locator("#cases tr").count();
    await p.goto(url);
    assert.deepEqual(await downloaded("#save"),base);
    const sample=await grab();
    assert.deepEqual(sample.map(x=>[x.installed,x.used,x.required,x.robust,x.ready]),[
      [4,3,1,true,true],[4,3,1,false,false],[4,3,1,true,false]]);
    assert.deepEqual(await downloaded("#results"),sample);
    await choose(1);
    assert.deepEqual(await downloaded("#one"),[base[1]]);
    await input("#who",64496);await select("#role","add");await click("#apply");
    assert.equal(await count(),4);assert((await grab())[3].ready);
    await click("#undo");assert.equal(await count(),3);
    await choose(2);await select("#rule","pqOnly");await click("#apply");
    assert((await grab())[3].ready);
    await input("#who",64500);await select("#role","add");await click("#apply");
    assert.equal(await p.evaluate(()=>editError),"actor");
    assert.equal(await count(),4);
    await preset("growth");
    assert.deepEqual((await grab()).map(x=>[x.installed,x.used,x.required,x.ready]),[[3,3,1,true],[4,4,2,false]]);
    await preset("roles");assert.deepEqual((await grab()).map(x=>[x.used,x.ready]),[[5,false],[5,true]]);
    await preset("loss");assert.deepEqual((await grab()).map(x=>[x.cut,x.ready]),[[2,true],[1,false]]);
    await preset("dual");assert.deepEqual((await grab()).map(x=>x.needsClassical),[[64498],[]]);
    await preset("known");
    assert.deepEqual(await downloaded("#save"),known);
    assert.deepEqual((await grab()).map(x=>[x.additionalChosen,x.additionalAny]),[[1,3],[1,4]]);
    for(const i of [0,1]){
      await choose(i);
      assert.deepEqual((await grab())[i].completions,{extra:2,total:"6",passing:i?"3":"5"});
      await p.locator("#moreSlider").press("ArrowRight");
      assert.deepEqual((await grab())[i].completions,{extra:3,total:"4",passing:i?"3":"4"});
      await input("#more",2);await p.locator("#more").press(i?"Tab":"Enter");
      assert.equal(await p.locator("#moreSlider").inputValue(),"2");
      assert.deepEqual(await downloaded("#save"),known);
      await click("#addSuggested");
      const added=(await grab())[2];
      assert(added.ready);assert.equal(added.additionalAny,0);
      assert.deepEqual((await downloaded("#one"))[0].signed,i===0?[1,4,2]:[2,4,1]);
      await click("#undo");assert.equal(await count(),2);
    }
    await preset("large");
    const high=await grab();
    assert.deepEqual(high.map(x=>[x.population,x.installed,x.used,x.required,x.served.length,x.signersForAnyPlacement]),
      [[1000,900,600,2,2,1000],[1000,900,600,2,1,1000],[1000,900,600,2,1,1000]]);
    assert.deepEqual(high.map(x=>[x.additionalChosen,x.additionalAny]),[[0,0],[0,0],[1,302]]);
    await choose(2);assert.deepEqual(high[2].completions,{extra:1,total:"302",passing:"1"});
    await input("#more",151);await p.locator("#more").press("Tab");
    const half=(await grab())[2].completions;
    assert.equal(2n*BigInt(half.passing),BigInt(half.total));assert(half.total.length>80);
    assert(await p.locator("#showCounts").isVisible());
    await choose(0);
    await select("#demands","1");await select("#rule","mixed");await click("#apply");
    assert.deepEqual((await grab())[3].policyGaps,[1000]);
    await input("#budget",2);await click("#apply");
    assert.equal((await grab())[4].signersForAnyPlacement,null);
    const saved=await downloaded("#save");await preset("roles");await open(saved);
    assert.deepEqual(saved,await downloaded("#save"));
    const a=base[0],b=a.demands[0];
    await open({...known[0],eligibleSigners:[1,2,3,4]});
    const narrower=(await grab())[0];
    assert.deepEqual([narrower.eligibleSigners,narrower.additionalChosen,narrower.additionalAny],[4,1,1]);
    await input("#who",5);await select("#role","add");await click("#apply");
    assert.equal(await p.evaluate(()=>editError),"actor");
    await open({...known[0],eligibleSigners:[1,4],testAdditional:0});
    assert.equal((await grab())[0].choiceStatus,"impossible");
    assert(await p.locator("#more").isDisabled());
    assert.equal(await p.locator('#paths [title="署名対象外"]').count(),2);
    const idle=Array.from({length:11},(_,i)=>10+i);
    await open({...a,population:a.population.concat(idle),installed:a.installed.concat(idle),
      demands:[{...b,paths:[idle]}]});
    const skipped=(await grab())[0];
    assert.equal(skipped.choiceStatus,"skipped");assert.equal(skipped.additionalChosen,null);
    assert.equal(skipped.additionalAny,13);
    assert.deepEqual(skipped.completions,{extra:1,total:"13",passing:null});
    await open({...known[0],losses:0,demands:[
      {...known[0].demands[0],paths:[[1,2],[1,3]]},{receiver:5,name:"B",paths:[[2,3],[4,3]]}],
      policies:[[6,"pqOnly"],[5,"legacy"]]});
    const joint=(await grab())[0];
    assert.deepEqual([joint.additionalChosen,joint.additionalAny],[1,4]);
    await click("#addSuggested");
    const changed=(await grab())[1];assert(changed.robust&&!changed.ready);
    assert.equal(changed.signers,3);assert.deepEqual(changed.policyGaps,[5]);
    await open({...a,name:"<b>not a heading</b>",population:a.population.concat(a.population),losses:10,
      demands:[{...b,paths:[[],[64496]]},{...b,paths:[]},{...b,receiver:64497,paths:[[64496,64496]]}]});
    assert.equal(await p.locator("#cases b").count(),0);
    const tricky=(await grab())[0];
    assert.equal(tricky.population,5);assert.deepEqual(tricky.targets,[64497,64498]);
    assert.deepEqual(tricky.demands.map(d=>d.activeCut),[6,0,1]);
    assert.equal(tricky.logRange,"impossible");
    for (const [doc,code] of [["[","syntax"],[[],"size"],[Array(33).fill(a),"size"],[{...a,losses:-1},"format"],
      [{...a,eligibleSigners:[64496]},"pool"],[{...a,eligibleSigners:a.population},"pool"],
      [{...a,testAdditional:3},"count"],[{...a,testAdditional:1.5},"count"],
      [{...a,population:[-1]},"id"],[{...a,signed:[64500]},"roles"],[{...a,policies:[[64500,"dual"]]},"policy"],
      [{...a,demands:[{...b,receiver:0}]},"demand"],[{...a,demands:[{...b,paths:[[b.receiver]]}]},"path"],
      [{...a,demands:[{...b,paths:Array(17).fill([])}]},"size"],[{...a,demands:[{...b,paths:Array(16).fill(Array(50).fill(64496))}]},"work"]]){
      await open(doc,code);
    }
    await p.goto(url+"?lang=en&case=large");
    assert.equal(await p.getAttribute("html","lang"),"en");assert.equal(await count(),3);
    const widths=[320,360,390,660,701,818,821,1280];
    for(const width of widths){
      await p.setViewportSize({width,height:840});
      for(const lang of ["ja","en"]){
        await click("#"+lang);
        for(const id of ["same","roles","growth","loss","dual","known","large"]){
          await preset(id);await choose(1);
          const layout=await p.evaluate(()=>[document.documentElement.scrollWidth,innerWidth,
            document.documentElement.lang,document.querySelector("#status").dataset.ok]);
          assert.equal(layout[0],layout[1],lang+"/"+id+" at "+width);
          assert.equal(layout[2],lang);assert(layout[3]==="true"||layout[3]==="false");
        }
      }
    }
    assert.deepEqual(issues,[]);
    for(const row of checked)if(row.out.population<=6)verifyCounts(row.input,row.out,row.suggestion);
    const more=enumerate();
    for(let i=0;i<more.length;i+=256){
      const chunk=more.slice(i,i+256);
      const answers=await p.evaluate(chunk=>chunk.map(z=>{
        const {out,cutSets,suggestion}=analyze(checkInput(z)[0]);return {out,cutSets,suggestion};
      }),chunk);
      for(const [j,item] of answers.entries()){
        verifyWitness(chunk[j],item.out,item.cutSets,true);
        verifyCounts(chunk[j],item.out,item.suggestion);
        checked.push({input:chunk[j],...item});
      }
    }
    for(let j=0;j<checked.length;j+=12000){
      const chunk=checked.slice(j,j+12000);
      const reference=lean(chunk.map(r=>r.input));
      assert.equal(reference.length,chunk.length);
      for(const [i,row] of chunk.entries()){
        assert.deepEqual(row.out,reference[i],"Mismatch in case "+(j+i));
        verifyWitness(row.input,row.out,row.cutSets,false);
      }
    }
    assert.deepEqual(lean(a),[sample[0]]);
    lean([{...a,signed:[64500]}],1);
    console.log(checked.length+" surveys matched Lean, including "+more.length+" exhaustive evaluations of cuts, chosen signers and arbitrary completions.");
    console.log("Seven examples, edits, loss and addition witnesses, 15 input errors, exact counts, exports, imports and 8 widths in both languages passed.");
  }finally{
    await browser.close();
  }
}
main().catch(e=>{console.error(e);process.exitCode=1});
