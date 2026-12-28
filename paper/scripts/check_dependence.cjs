/* Exercise the offline view against an independent enumeration of
   feasible 2×2 tables. The reference reconstructs protocol outcomes
   from sizes and matching rules without reading the page's truth bits. */
"use strict";
const assert=require("node:assert/strict");
const path=require("node:path");
const {pathToFileURL}=require("node:url");
const {openBrowser}=require("./browser.cjs");
const file=pathToFileURL(path.resolve(__dirname,"../dependence.html")).href;
const ids=["dns","tls","quic","ike","sshAny","sshReserve"];
const english=["DNSSEC","TLS 1.3","QUIC","IKEv2","SSH · Initial","SSH · Reserve"];
const japanese=["DNSSEC","TLS 1.3","QUIC","IKEv2","SSH・通常","SSH・予備"];
const presets=["lower","independent","upper"];
const states=[[1,1],[1,0],[0,1],[0,0]];

function wire(stream,floor){
  let total=0;
  while(stream>0){
    const carried=Math.min(1286,stream);
    total+=Math.max(floor,64+carried);
    stream-=carried;
  }
  return total;
}
function checks(x,y){
  // DNSKEY baseline, two keys, and one RRSIG, plus one key and signature during overlap.
  const k=pk=>2+10+4+pk;
  const sig=n=>2+10+18+13+n;
  const dnsBytes=x?307+2*k(1312)+sig(2420)+k(1952)+sig(3309):307+2*k(1952)+sig(3309);
  const dns=dnsBytes<=1232||dnsBytes<=(y?8192:12288);

  // The client accepts one exact signature scheme for the leaf and issuer.
  const credential=x?"sha2-128s":"shake-128s";
  const allowed=[y?"sha2-128s":"shake-128s"];
  const tls=allowed.includes(credential)&&32+2*7856+334<=16384;

  // QUIC packs Initial and Handshake bytes separately. The mandatory
  // first share is also the one selected by the server.
  const client=280+6+4+1216+(x?4+1249:0);
  const auth=338+(y?1312+2*2420:2592+2*4627);
  const offered=wire(client,1200);
  const response=wire(98+8+1120,1200)+wire(312+auth,0);
  const quic=response<=3*offered;

  // In IKEv2 the responder must also advertise fragmentation when needed.
  const bodies=y?[808,776,256,256]:[1192,1096,256,256];
  const ike=bodies.every(n=>57+n<=1232||(x&&Math.ceil(n/(1232-61))<=16));

  // SSH filters exact names to hybrid KEXs with composite host signatures.
  const methods=[["ml",1670,5560],["ml",1254,5048],["ml",1221,5015],
    ["sn",1195,4966],["sn",1195,4966]];
  const choose=removed=>methods.some(([family,init,reply])=>
    removed!==family&&init<=(x?1221:1195)&&reply<=(y?5015:4966));
  return [dns,tls,quic,ike,choose(null),[null,"classical","sn","ml"].every(choose)].map(Boolean);
}
const pass=states.map(pair=>checks(...pair));
function passing(cells){
  return ids.map((_,i)=>cells.reduce((total,n,j)=>pass[j][i]?total+n:total,0));
}

// Enumerate 10,000 equally likely slots. For each allocation satisfying
// both margins, measure all six checks and retain the observed extrema.
// Independence is detected via equality of the two cross products.
const cache=new Map();
function reference(r,s){
  const key=[r,s].join("/");
  if(cache.has(key))return cache.get(key);
  const rows=ids.map(()=>({low:Infinity,high:-Infinity}));
  const tables=[];
  let independent;
  for(let both=0;both<=10000;both++){
    const xOnly=r*100-both;
    const yOnly=s*100-both;
    const neither=(100-r)*100-yOnly;
    if(xOnly<0||yOnly<0||neither<0)continue;
    const cells=[both,xOnly,yOnly,neither];
    const totals=passing(cells);
    if(neither*both===xOnly*yOnly){
      assert.equal(independent,undefined);
      independent=both;
      rows.forEach((row,i)=>row.independent=totals[i]);
    }
    rows.forEach((row,i)=>{
      if(row.low>totals[i])row.low=totals[i];
      if(row.high<totals[i])row.high=totals[i];
    });
    tables.push(cells);
  }
  assert.notEqual(independent,undefined);
  const lower=tables[0][0],upper=tables.at(-1)[0];
  assert.equal(upper-lower+1,tables.length);
  const result={
    lower,upper,independent,
    at(u){
      const cells=tables[u-lower];
      assert(cells,"Infeasible overlap "+u+" for "+key);
      const totals=passing(cells);
      return {cells,rows:rows.map((row,i)=>({...row,current:totals[i]}))};
    }
  };
  cache.set(key,result);
  return result;
}
const pct=n=>String(Math.trunc(n/100))+(n%100?"."+String(n%100).padStart(2,"0").replace(/0$/,""):"")+"%";
const label=(min,max)=>min===max?pct(min):pct(min)+" – "+pct(max);

async function main(){
  const {browser,page,click}=await openBrowser();
  const errors=[];
  page.on("pageerror",e=>errors.push(e.message));
  page.on("console",msg=>{if(msg.type()==="error")errors.push(msg.text())});
  await page.route(/^https?:/,route=>{
    errors.push("Unexpected request "+route.request().url());
    return route.abort();
  });
  const fill=(id,n)=>page.locator("#"+id).fill(String(n));
  const select=id=>page.locator("#event").selectOption(id);

  async function screen(r,s,u,id,lang,mode){
    const ref=reference(r,s);
    const {cells,rows}=ref.at(u);
    const active=ids.indexOf(id);
    const data=await page.evaluate(()=>{
      const byId=id=>document.getElementById(id);
      const getText=id=>byId(id).textContent;
      const get=(n,attr)=>n.getAttribute(attr);
      const number=n=>[Number(n.dataset.bp),n.textContent];
      return {
        lang:document.documentElement.lang,title:document.title,
        language:document.querySelector(".lang [aria-pressed=true]").id,
        back:byId("back").href,article:byId("article").href,
        spoken:getText("spoken"),event:byId("event").value,goal:getText("goal"),
        options:[...byId("event").options].map(n=>n.textContent),
        glossary:[...document.querySelectorAll("#glossary dt")].map(n=>n.textContent),
        controls:["r","s","u"].map(id=>[
          Number(byId(id).value),get(byId(id),"aria-valuetext"),...number(byId(id+"Value"))
        ]),
        limits:[Number(byId("u").min),Number(byId("u").max),byId("u").disabled],
        preset:[...document.querySelectorAll(".presets button")].map(b=>[
          b.id,get(b,"aria-pressed"),...number(b.querySelector("b"))
        ]),
        rows:[...byId("rows").rows].map(tr=>{
          const [check,range,ind,now]=[...tr.cells];
          const strip=range.querySelector(".strip");
          return {
            id:tr.dataset.event,selected:tr.dataset.current,
            pressed:get(check.querySelector("button"),"aria-pressed"),
            low:Number(range.dataset.low),high:Number(range.dataset.high),
            label:range.firstElementChild.textContent,
            strip:["--lo","--span","--ind","--now"].map(v=>strip.style.getPropertyValue(v)),
            independent:number(ind),current:number(now)
          };
        }),
        detail:number(byId("success")),total:getText("total"),
        names:["x1","x0","y1","y0"].map(getText),
        cells:[...document.querySelectorAll("#matrix td")].map(td=>[
          td.dataset.state,td.dataset.pass,td.querySelector("span").textContent,...number(td.querySelector("strong"))
        ])
      };
    });
    const names=lang==="en"?english:japanese;
    assert.equal(data.lang,lang);
    assert.equal(data.language,lang);
    assert.match(data.title,lang==="en"?/overlap/:/重なり/);
    assert.equal(data.back,new URL("index.html?lang="+lang+"#try",file).href);
    assert.equal(data.article,new URL("read-"+lang+".html#sec-response",file).href);
    assert.deepEqual(data.options,names);
    assert.equal(data.glossary.length,ids.length);
    assert.equal(data.glossary[active],names[active]+" · "+data.goal);
    assert(data.spoken.includes(names[active])&&data.spoken.includes(pct(u)));
    assert.equal(data.event,id);
    assert.deepEqual(data.controls,[[r,pct(100*r),100*r,pct(100*r)],[s,pct(100*s),100*s,pct(100*s)],[u,pct(u),u,pct(u)]]);
    assert.deepEqual(data.limits,[ref.lower,ref.upper,ref.lower===ref.upper]);
    assert.deepEqual(data.preset,presets.map(name=>[name,String(name===mode),ref[name],pct(ref[name])]));
    assert.deepEqual(data.rows,rows.map(({low,high,independent,current},i)=>({
      id:ids[i],selected:String(i===active),pressed:String(i===active),
      low,high,label:label(low,high),strip:[pct(low),pct(high-low),pct(independent),pct(current)],
      independent:[independent,pct(independent)],current:[current,pct(current)]
    })));
    const success=rows[active].current;
    assert.deepEqual(data.detail,[success,pct(success)]);
    assert.equal(new Set(data.names).size,4);
    const ok=lang==="en"?"✓ Pass":"✓ 成功",fail=lang==="en"?"× Fail":"× 失敗";
    assert.deepEqual(data.cells,cells.map((n,j)=>[
      states[j].join(""),String(pass[j][active]),pass[j][active]?ok:fail,n,pct(n)
    ]));
    const terms=cells.filter((_,j)=>pass[j][active]).map(pct);
    assert.equal(data.total,terms.length===1?terms[0]:terms.join(" + ")+" = "+pct(success));
  }

  async function layout(width,scheme){
    await page.setViewportSize({width,height:900});
    await page.emulateMedia({colorScheme:scheme});
    const result=await page.evaluate(()=>{
      const q=selector=>[...document.querySelectorAll(selector)];
      const bounds=n=>n.getBoundingClientRect();
      const items=q("button,input,select,.panel,#matrix td,#matrix th,.strip,.strip i,.caption,.equation,#scores tbody td");
      const cut=items.filter(n=>{
        const rect=bounds(n);
        return rect.left< -1||rect.right>window.innerWidth+1||rect.height<1||
          (n.clientWidth>0&&n.scrollWidth>n.clientWidth+2&&!n.classList.contains("strip"));
      }).map(n=>[n.id||n.tagName,n.className,n.textContent.slice(0,35),n.clientWidth,n.scrollWidth]);
      return {
        overflow:document.documentElement.scrollWidth-window.innerWidth,cut,
        theme:getComputedStyle(document.documentElement).colorScheme,
        labels:q("input,select").every(n=>n.labels.length>0),
        names:q("button").every(n=>n.textContent.trim()||n.getAttribute("aria-label")),
        labelsFit:q(".presets span").every(n=>bounds(n).height<23),
        unique:q("[id]").length===new Set(q("[id]").map(n=>n.id)).size,
        groups:q("#matrix td").every(n=>bounds(n).width>=80&&bounds(n).height>=60),
        align:Math.abs(bounds(document.getElementById("r")).y-bounds(document.getElementById("s")).y),
        refs:["aria-labelledby","aria-describedby","aria-controls"].every(key=>
          q("["+key+"]").every(el=>el.getAttribute(key).split(" ").every(id=>document.getElementById(id)))),
        translated:q("[data-en]").every(el=>document.documentElement.lang==="en"?
          el.textContent===el.dataset.en:el.textContent!==el.dataset.en)
      };
    });
    const context=width+"px, "+scheme+" · "+JSON.stringify(result);
    assert.equal(result.theme,scheme);
    assert(result.overflow<=1&&result.align<=1,context);
    assert(result.names&&result.labels&&result.groups&&result.refs&&result.unique&&result.translated&&result.labelsFit,context);
    assert.deepEqual(result.cut,[],context);
  }

  try{
    await page.goto(file);
    await screen(80,75,6000,"dns","ja","independent");
    for(const lang of ["en","ja"]){
      await page.goto(file+"?case=dependence&lang="+lang);
      await screen(80,75,6000,"dns",lang,"independent");
      for(const id of ids){
        await click('[data-event="'+id+'"] button');
        await screen(80,75,6000,id,lang,"independent");
        for(const p of ["lower","upper","independent"]){
          await click("#"+p);
          await screen(80,75,reference(80,75)[p],id,lang,p);
        }
      }
      await click("#inputs summary");
      assert(await page.locator("#glossary").isVisible());
      await fill("r",83);
      await fill("s",67);
      await fill("u",6013);
      const widths=[320,345,360,375,390,470,520,521,540,620,768,935,936,1024,1120,1280,1440];
      for(const [i,width] of widths.entries()){
        const id=ids[i%ids.length];
        await select(id);
        await screen(83,67,6013,id,lang,"manual");
        await layout(width,i%2?"dark":"light");
      }
      await layout(320,"dark");
      await click('[data-event="tls"] button');
      await screen(83,67,6013,"tls",lang,"manual");
      assert(await page.locator("#detail").evaluate(el=>el.getBoundingClientRect().top<100));
      await click("#reset");
      await screen(80,75,6000,"dns",lang,"independent");
      await page.setViewportSize({width:1220,height:860});
    }
    // Preserve the chosen interpretation and the exact table on a language change.
    await select("ike");
    await fill("u",7031);
    await click("#en");
    await screen(80,75,7031,"ike","en","manual");
    await page.locator("#u").press("ArrowLeft");
    await screen(80,75,7030,"ike","en","manual");
    await fill("r",20);
    await screen(20,75,2000,"ike","en","manual");
    await fill("r",98);
    await screen(98,75,7300,"ike","en","manual");
    await click("#lower");
    await fill("s",59);
    await screen(98,59,5700,"ike","en","lower");
    await click("#upper");
    await fill("r",31);
    await screen(31,59,3100,"ike","en","upper");
    await click("#independent");
    for(const [r,s] of [[0,0],[0,100],[100,0],[100,100],[0,75],[99,1],[1,99],[57,68],[49,51],[50,50],[99,99]]){
      await fill("r",r);await fill("s",s);
      await screen(r,s,r*s,"ike","en","independent");
    }
    // Compare the calculation against all feasible overlap allocations for
    // a grid of marginals, including singular and asymmetric cases.
    const grid=[0,1,9,19,25,39,49,50,51,64,75,80,93,99,100];
    const inputs=[];
    for(const r of grid)for(const s of grid){
      const ref=reference(r,s);
      const samples=[ref.lower,ref.upper,ref.independent,Math.floor((ref.lower+ref.upper)/2)];
      for(const u of new Set(samples))inputs.push([r,s,u]);
    }
    const actual=await page.evaluate(zs=>zs.map(([r,s,u])=>evaluate(r,s,u)),inputs);
    inputs.forEach(([r,s,u],i)=>assert.deepEqual(actual[i],reference(r,s).at(u),[r,s,u].join(",")));
    assert.deepEqual(errors,[]);
    console.log("Verified 6 protocol checks, "+inputs.length+" joint tables, 2 languages and 17 viewport widths ("+
      (process.env.PAPER_BROWSER||"chrome")+").");
  }finally{
    await browser.close();
  }
}
main().catch(err=>{console.error(err);process.exitCode=1});
