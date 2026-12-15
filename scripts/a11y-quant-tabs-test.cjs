// R11 / F15: WCAG 2.2 AA gaps in the map (index.html) and the city (city.html): names, roles, states, keyboard, focus ring.
// Runs against the test server of `npm run e2e` (MIND_E2E_URL), never against the user's app.
const { baseUrl } = require("./e2e/base-url.cjs");
const fs = require("node:fs"),
  path = require("node:path"),
  os = require("node:os");
const { test, before, after } = require("node:test");
const assert = require("node:assert/strict");
let pw;
try {
  pw = require("playwright");
} catch {
  for (const d of fs.readdirSync(path.join(os.homedir(), ".npm", "_npx"))) {
    try {
      pw = require(path.join(os.homedir(), ".npm", "_npx", d, "node_modules", "playwright"));
      break;
    } catch {
      /* next */
    }
  }
}

let browser, map, city;

before(async () => {
  browser = await pw.chromium.launch({
    executablePath: "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    headless: true,
    args: ["--enable-webgl", "--ignore-gpu-blocklist"],
  });
});
after(async () => {
  await browser?.close();
});

test("city: quant tabs follow the tab pattern with arrow keys", async () => {
  // The minimal fixture has no Quant node: add one (plus its four desks) to the state the page reads, then open the workbench by keyboard.
  const q = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  const desks = ["strategien", "allocation", "live-produkt", "werkstatt-code-daten-ablage"];
  await q.route("**/api/state", async (route) => {
    const res = await route.fetch();
    const st = await res.json();
    const mk = (id, title) => ({
      id,
      title,
      type: "Thema",
      summary: "Test",
      status: "offen",
      createdAt: "2026-01-01T00:00:00.000Z",
      updatedAt: "2026-01-01T00:00:00.000Z",
    });
    st.nodes.push(mk("quant", "Quant"), ...desks.map((id) => mk(id, id)));
    st.edges = [...(st.edges || []), ...desks.map((id) => ({ from: "quant", to: id, primary: true }))];
    await route.fulfill({ response: res, json: st });
  });
  await q.addInitScript(() => {
    try {
      localStorage.setItem("mind-city-hud-activity", "1");
    } catch {
      /* ignore */
    }
  }); // the activity side panel is collapsed by default
  await q.goto(baseUrl() + "/city.html?hour=15", { waitUntil: "domcontentloaded" });
  await q.waitForFunction(
    () => window.__quantOffice && __cityFlight.stats.ready && __mindCity.live.mode === "live",
    {},
    { timeout: 120000 },
  );
  await q.waitForSelector("#quantPilot", { state: "visible", timeout: 30000 }).catch(async () => {
    throw new Error(
      "Error: pilot not visible " +
        JSON.stringify(
          await q.evaluate(() => {
            const e = document.getElementById("quantPilot");
            const r = e.getBoundingClientRect();
            const cs = getComputedStyle(e);
            return {
              hidden: e.hidden,
              disp: cs.display,
              vis: cs.visibility,
              r: [r.x, r.y, r.width, r.height],
              pd: getComputedStyle(e.parentElement).display,
              body: document.body.className,
              ps: document.getElementById("panel").getAttribute("style"),
              w: innerWidth,
              h: innerHeight,
            };
          }),
        ),
    );
  });
  await q.focus("#quantPilot");
  await q.keyboard.press("Enter");
  await q.waitForFunction(() => __quantOffice.state === "inside", {}, { timeout: 20000 });
  await q.focus("#quantMind");
  await q.keyboard.press("Enter");
  await q.waitForSelector("#quantNode:not([hidden])");
  const r = await q.evaluate(() => {
    const tabs = [...document.querySelectorAll("[data-qw-tab]")];
    return {
      list: document.querySelector(".qw-tabs").getAttribute("role"),
      tabs: tabs.map((t) => [t.getAttribute("aria-selected"), t.tabIndex, t.getAttribute("aria-controls")]),
      panel: document.getElementById("quantContent").getAttribute("role"),
    };
  });
  assert.equal(r.list, "tablist");
  assert.equal(r.panel, "tabpanel");
  assert.ok(
    r.tabs.every(([sel, , ctl]) => sel !== null && ctl),
    "tabs need aria-selected and aria-controls: " + JSON.stringify(r.tabs),
  );
  assert.equal(r.tabs.filter(([, ti]) => ti === 0).length, 1, "exactly one tab is in the tab order");
  await q.focus("[data-qw-tab]:nth-child(1)");
  await q.keyboard.press("ArrowRight");
  assert.equal(
    await q.evaluate(() => document.activeElement.dataset.qwTab),
    "tasks",
    "ArrowRight must move to the next tab, focus is on: " +
      (await q.evaluate(() => document.activeElement.outerHTML.slice(0, 100))),
  );
  await q.keyboard.press("End");
  assert.equal(await q.evaluate(() => document.activeElement.dataset.qwTab), "decisions");
  await q.keyboard.press("Home");
  assert.equal(await q.evaluate(() => document.activeElement.dataset.qwTab), "overview");
  assert.equal(
    await q.evaluate(() => document.querySelector('[data-qw-tab="overview"]').getAttribute("aria-selected")),
    "true",
    "selected tab must announce aria-selected=true",
  );
  await q.keyboard.press("ArrowRight");
  assert.equal(
    await q.evaluate(() => document.querySelector('[data-qw-tab="tasks"]').getAttribute("aria-selected")),
    "true",
    "arrow key must also select the tab",
  );
  assert.equal(
    await q.evaluate(() => document.querySelector('[data-qw-tab="overview"]').tabIndex),
    -1,
    "only the selected tab stays in the tab order",
  );
});
