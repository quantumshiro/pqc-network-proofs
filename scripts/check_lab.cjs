// Optional browser checks. Run after lake build. See docs/reproduction.md.
const {chromium} = require("playwright-core");
const {execFileSync} = require("node:child_process");
const {pathToFileURL} = require("node:url");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const root = path.resolve(__dirname, "..");

function verifyPlans(views) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "networkPQC-lab-"));
  try {
    const file = path.join(dir, "scenarios.json");
    fs.writeFileSync(file, JSON.stringify(views.map(v => v.scenario)));
    const out = execFileSync("lake", ["env", "lean", "--run", "Tools/Waves.lean", "--compare-json", file],
                             {cwd: root, encoding: "utf8", maxBuffer: 8 * 1024 * 1024});
    const results = JSON.parse(out);
    assert.equal(results.length, views.length);
    for (const [i, result] of results.entries()) {
      const view = views[i];
      const p = view.partial ? result.interleaved : result.atomic;
      const criteria = [p.eligible.length, p.basic, p.oneName, p.oneFamily];
      assert.deepEqual(view.metrics, criteria.map(n => n == null ? "不可" : n + "/ 15"));
      assert.equal(result.trials.length, 17);
      assert.equal(view.rows.length, result.trials.length);
      for (const [j, {suite, draft, result: r}] of result.trials.entries()) {
        const row = view.rows[j], size = r.sizes[0];
        assert.equal(row[0], suite + (draft ? "（草案）" : ""));
        assert.deepEqual(row.slice(3, 6), [size.pq, size.dual, r.plan?.width ?? "—"]);
        if (!draft) {
          const eligible = ["同一方式", "個別に可", "全拠点同時"].includes(row[6]);
          assert.equal(eligible, p.eligible.includes(suite));
        }
      }
    }
  } finally {
    fs.rmSync(dir, {recursive: true, force: true});
  }
}

async function inspect(page) {
  const errors = [], views = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("console", m => { if (m.type() === "error") errors.push(m.text()); });
  await page.route(/^https?:/, request => {
    errors.push(request.request().url());
    return request.abort();
  });
  await page.goto(pathToFileURL(path.join(root, "docs/algorithms-lab.html")).href);
  const cards = () => page.locator("#metrics strong").allTextContents();
  const how = () => page.textContent("#how");
  const tab = mode => page.click('[data-mode="' + mode + '"]');
  const select = (id, value) => page.selectOption("#" + id, value);
  const fill = (id, n) => page.fill("#" + id, String(n));
  const toggle = (id, value) => page.click("#" + id + ' [data-value="' + value + '"]');
  async function download(id) {
    const pending = page.waitForEvent("download", {timeout: 8000});
    await page.click("#" + id);
    return fs.readFileSync(await (await pending).path(), "utf8");
  }
  async function checkExport() {
    const [scenario] = JSON.parse(await download("save"));
    const rows = await page.evaluate(() => csvRows.slice(1));
    const partial = await page.isVisible('#visibility [data-value="parts"][aria-pressed="true"]');
    views.push({scenario, rows, metrics: await cards(), partial});
  }
  async function csv(count) {
    const lines = (await download("csv")).trim().split("\n");
    assert.equal(lines.length, count + 1);
    assert(lines.every(row => row.split('","').length === lines[0].split('","').length));
  }

  assert.deepEqual(errors, []);
  assert.deepEqual(await cards(), ["5/ 15", "14/ 15", "14/ 15", "15/ 15"]);
  await csv(17);
  await checkExport();
  await toggle("visibility", "parts");
  assert.deepEqual(await cards(), ["3/ 15", "15/ 15", "15/ 15", "不可"]);
  await checkExport();
  for (const name of ["roll", "same", "long", "basic"]) {
    await select("preset", name);
    await checkExport();
  }
  // Start a fresh page for manual scenarios and for the CSV checks.
  await page.reload();
  await fill("hops", 0);
  assert(await page.isDisabled("#save") && await page.isHidden("#results"));
  await fill("hops", 1);
  await fill("extra", 0);
  await fill("roles", 11);
  await checkExport();
  await page.uncheck("#dual");
  await checkExport();
  await select("old", "FN-DSA-1024");
  await toggle("visibility", "parts");
  await checkExport();
  await fill("extra", 1000000);
  await checkExport();
  await page.reload();
  await page.uncheck("#draft");
  await csv(15);
  await page.check("#draft");

  await tab("dns");
  await csv(17);
  assert.equal((await cards())[0], "15/ 15");
  await toggle("keys", "overlap");
  assert.equal((await cards())[0], "11/ 15");
  await fill("tcp", 0);
  assert.equal((await cards())[0], "0/ 15");

  await tab("tls");
  await csv(17);
  assert.equal((await cards())[0], "5/ 15");
  await toggle("certs", "intermediate");
  assert.equal((await cards())[0], "2/ 15");
  await toggle("certs", "direct");

  await tab("quic");
  await csv(17);
  for (const [n, expected] of [[0, 0], [275, 0], [276, 1]]) {
    await fill("credit", n);
    assert.equal((await cards())[0], expected + "/ 15");
  }
  await fill("credit", 0);
  await select("kem", "3");
  assert.equal((await cards())[0], "2/ 15");

  await tab("ike");
  await csv(6);
  assert.deepEqual(await cards(), ["3/ 3", "3/ 3", "256B", "1個 / 方向"]);
  await toggle("agree", "one");
  assert.deepEqual((await cards()).slice(0, 2), ["1/ 3", "0/ 3"]);
  await select("ike-auth", "ML-DSA-44");
  assert.deepEqual((await cards()).slice(0, 2), ["0/ 3", "0/ 3"]);
  await toggle("agree", "both");
  await fill("fragments", 3);
  await fill("datagrams", 11);
  assert.deepEqual(await cards(), ["2/ 3", "0/ 3", "2,676B", "3個 / 方向"]);
  await select("ike-auth", "ML-DSA-65");
  await fill("datagrams", 13);
  assert.equal((await cards())[0], "0/ 3");
  await fill("fragments", 4);
  assert.equal((await cards())[0], "2/ 3");
  await fill("datagrams", 12);
  assert.equal((await cards())[0], "1/ 3");

  await tab("ssh");
  await csv(6);
  assert.deepEqual(await cards(), ["5個", "3個", "2/ 2", "選択可"]);
  assert((await how()).includes("mlkem768x25519-sha256"));
  await fill("reply-cap", 5014);
  assert((await how()).includes("sntrup761x25519-sha512"));
  assert.deepEqual(await cards(), ["5個", "2個", "1/ 2", "不可"]);
  await fill("reply-cap", 5015);
  await select("retire", "ML-KEM");
  assert.deepEqual(await cards(), ["5個", "2個", "1/ 2", "不可"]);
  await select("retire", "");
  await select("client", "standard");
  await select("server", "legacy");
  assert.deepEqual(await cards(), ["0個", "0個", "0/ 2", "不可"]);
  await select("client", "sn");
  assert((await how()).includes("@openssh.com"));
  await select("client", "all");
  await select("server", "all");
  await page.uncheck("#ssh-host");
  assert.equal((await cards())[3], "不可");

  for (const width of [1290, 1030, 820, 390, 340]) {
    await page.setViewportSize({width, height: 920});
    for (const mode of ["bgp", "dns", "tls", "quic", "ike", "ssh"]) {
      await tab(mode);
      assert(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), mode + " " + width);
      assert.equal(await page.isVisible("#save"), mode === "bgp");
    }
  }
  assert.deepEqual(errors, []);
  return views;
}

async function main() {
  const opts = process.env.CHROME_BIN ? {executablePath: process.env.CHROME_BIN} : {channel: "chrome"};
  const browser = await chromium.launch({headless: true, ...opts});
  let views;
  try {
    views = await inspect(await browser.newPage({viewport: {width: 1290, height: 920}}));
  } finally {
    await browser.close();
  }
  verifyPlans(views);
  console.log("6 offline protocol views and 5 widths checked. Lean agrees with " +
    views.length + " BGPsec exports, " + (17 * views.length) + " rows and " + (4 * views.length) + " metrics.");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
