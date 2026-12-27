/* Shared by the four offline checks. No browser installation when reading. */
"use strict";
const {chromium, firefox, webkit}=require("playwright-core");

async function openBrowser() {
  const name=process.env.PAPER_BROWSER || "chrome";
  const engines=new Map([["chrome", chromium], ["chromium", chromium], ["firefox", firefox], ["webkit", webkit]]);
  if(!engines.has(name))throw new Error("PAPER_BROWSER must be chrome, chromium, firefox or webkit.");
  const options=name!=="chrome" ? {} : process.env.CHROME_BIN ?
    {executablePath:process.env.CHROME_BIN} : {channel:"chrome"};
  const touch=name==="webkit";
  const browser=await engines.get(name).launch(options);
  try {
    const page=await browser.newPage({acceptDownloads:true,hasTouch:touch});
    const click=selector=>touch?page.locator(selector).tap():page.locator(selector).click();
    return {browser,page,click};
  } catch(error) {
    await browser.close();
    throw error;
  }
}
module.exports={openBrowser};
