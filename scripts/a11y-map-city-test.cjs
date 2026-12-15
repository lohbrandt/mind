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
  map = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  await map.goto(baseUrl() + "/", { waitUntil: "load" });
  await map.waitForSelector("#nodes > *", { timeout: 30000 });
  city = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  await city.goto(baseUrl() + "/city.html?hour=15", { waitUntil: "domcontentloaded" });
  await city.waitForFunction(
    () => window.__mindCity && document.getElementById("loading")?.classList.contains("hidden"),
    {},
    { timeout: 120000 },
  );
  await city.waitForTimeout(500);
});
after(async () => {
  await browser?.close();
});

// ---- Map ----
test("map: the drawing surface has a name and a role", async () => {
  const r = await map.evaluate(() => {
    const m = document.getElementById("map");
    return { label: m.getAttribute("aria-label"), role: m.getAttribute("role") };
  });
  assert.ok(r.label && r.role, "svg#map needs role and aria-label: " + JSON.stringify(r));
});

test("map: rotation slider has a name and a visible focus ring", async () => {
  await map.focus("#rot-slider");
  await map.keyboard.press("Shift+Tab");
  await map.keyboard.press("Tab");
  const r = await map.evaluate(() => {
    const e = document.getElementById("rot-slider"),
      s = getComputedStyle(e);
    return {
      focused: document.activeElement === e,
      name: e.getAttribute("aria-label") || e.labels?.[0]?.innerText || "",
      ring: (s.outlineStyle !== "none" && parseFloat(s.outlineWidth) > 0) || s.boxShadow !== "none",
    };
  });
  assert.ok(r.focused, "slider not reachable by keyboard");
  assert.ok(r.name, "slider has no accessible name");
  assert.ok(r.ring, "slider shows no focus ring");
  await map.keyboard.press("ArrowRight");
  await map.keyboard.press("ArrowRight");
  assert.equal(
    await map.evaluate(() => document.activeElement?.id),
    "rot-slider",
    "keyboard use must not drop the focus",
  );
});

test("map: voice-chat input shows a focus ring", async () => {
  const r = await map.evaluate(() => {
    const e = document.getElementById("vc-in");
    if (!e) return { missing: true };
    e.focus({ focusVisible: true });
    const s = getComputedStyle(e);
    const w = e.closest(".typed");
    const ws = w ? getComputedStyle(w) : null;
    const any = (x) => x && ((x.outlineStyle !== "none" && parseFloat(x.outlineWidth) > 0) || x.boxShadow !== "none");
    return { ring: any(s) || any(ws) || (e.matches(":focus-within") && any(getComputedStyle(w, ":focus-within"))) };
  });
  assert.ok(!r.missing, "#vc-in missing");
  assert.ok(r.ring, "vc-in has no visible focus indicator");
});

test("map: every field of the connections panel has an accessible name", async () => {
  const bad = await map.evaluate(() =>
    ["ct-search", "ct-text", "ct-person", "ct-new", "ct-labels", "ct-other", "ct-relation"].filter((id) => {
      const e = document.getElementById(id);
      return !e || !(e.getAttribute("aria-label") || e.labels?.[0]?.innerText);
    }),
  );
  assert.deepEqual(bad, [], "fields without a name: " + bad.join(", "));
});

test("map: file input for audio is not exposed unnamed", async () => {
  const bad = await map.evaluate(
    () =>
      [...document.querySelectorAll("input[type=file]")].filter(
        (e) => !e.hidden && !e.getAttribute("aria-label") && !e.labels?.length,
      ).length,
  );
  assert.equal(bad, 0);
});

// ---- City ----
test("city: the 3D scene has a name and a role", async () => {
  const r = await city.evaluate(() => {
    const c = document.querySelector("#stage canvas");
    return { label: c?.getAttribute("aria-label"), role: c?.getAttribute("role") };
  });
  assert.ok(r.label && r.role, "canvas needs role and aria-label: " + JSON.stringify(r));
});

test("city: search field has a visible-independent label", async () => {
  const r = await city.evaluate(() => {
    const e = document.getElementById("mindSearch");
    return e.getAttribute("aria-label") || e.labels?.[0]?.innerText || "";
  });
  assert.ok(r, "#mindSearch has only a placeholder");
});

test("city: close buttons and move pad have real names", async () => {
  const r = await city.evaluate(() => ({
    close: document.getElementById("close").getAttribute("aria-label"),
    quant: document.getElementById("quantNodeClose").getAttribute("aria-label"),
    pad: document.getElementById("nickPad").getAttribute("role"),
  }));
  assert.ok(r.close, "#close has only the × sign");
  assert.ok(r.quant, "#quantNodeClose has only the × sign");
  assert.equal(r.pad, "group", "#nickPad has aria-label but no role");
});

test("city: dock is a named navigation and toggle buttons expose their state", async () => {
  const r = await city.evaluate(() => ({
    nav: document.getElementById("dock").getAttribute("aria-label"),
    toggles: ["labelsToggle"].map((id) => [id, document.getElementById(id).getAttribute("aria-pressed")]),
    speeds: [...document.querySelectorAll("[data-speed]")].map((b) => [
      b.dataset.speed,
      b.getAttribute("aria-pressed"),
      b.classList.contains("active"),
    ]),
  }));
  assert.ok(r.nav, "nav#dock has no name");
  for (const [id, v] of r.toggles) assert.ok(v === "true" || v === "false", id + " has no aria-pressed");
  for (const [s, v, on] of r.speeds)
    assert.equal(v, String(on), `speed ${s}× aria-pressed must follow the active state`);
});

// The built page folds some controls into the HUD "More" menu: open it by keyboard when the control is not visible.
async function reveal(sel) {
  if (await city.locator(sel).isVisible()) return;
  await city.focus("#hudMore");
  await city.keyboard.press("Enter");
}

test("city: speed buttons update aria-pressed after a click", async () => {
  await reveal('[data-speed="4"]');
  await city.focus('[data-speed="4"]');
  await city.keyboard.press("Enter");
  const r = await city.evaluate(() =>
    [...document.querySelectorAll("[data-speed]")].map((b) => [b.dataset.speed, b.getAttribute("aria-pressed")]),
  );
  assert.deepEqual(r, [
    ["1", "false"],
    ["4", "true"],
    ["16", "false"],
  ]);
  await reveal('[data-speed="1"]');
  await city.focus('[data-speed="1"]');
  await city.keyboard.press("Enter");
});

test("city: labels toggle flips aria-pressed with the keyboard", async () => {
  const pressed = (v) =>
    city.waitForFunction((x) => document.getElementById("labelsToggle").getAttribute("aria-pressed") === x, v, {
      timeout: 2000,
    });
  await reveal("#labelsToggle");
  await city.focus("#labelsToggle");
  await city.keyboard.press("Enter");
  await pressed("false");
  await reveal("#labelsToggle");
  await city.focus("#labelsToggle");
  await city.keyboard.press("Enter");
  await pressed("true");
});

test("city: loading and status lines are live regions", async () => {
  const r = await city.evaluate(() =>
    ["loading", "dataStatus", "residentStatus", "nickStatus", "spaceStatus", "quantStatus"].map((id) => {
      const e = document.getElementById(id);
      return [id, e.getAttribute("aria-live") || e.getAttribute("role")];
    }),
  );
  const bad = r.filter(([, v]) => !v).map(([id]) => id);
  assert.deepEqual(bad, [], "not announced: " + bad.join(", "));
});

test("city: opening the details panel announces title and text", async () => {
  await city.evaluate(() => {
    document.getElementById("detailKind").textContent = "Place";
    document.getElementById("detailTitle").textContent = "Test Tower";
    document.getElementById("detailText").textContent = "Twelve floors.";
    document.getElementById("detail").classList.remove("hidden");
  });
  await city.waitForFunction(
    () => /Test Tower/.test(document.getElementById("a11yAnnounce")?.textContent || ""),
    {},
    { timeout: 3000 },
  );
  assert.equal(await city.getAttribute("#detail", "role"), "region");
  await city.evaluate(() => document.getElementById("detail").classList.add("hidden"));
});

test("city: attribution link is at least 24 px high", async () => {
  const h = await city.evaluate(() => {
    const a = document.querySelector("#attribution a");
    a.closest("#attribution").classList.remove("hidden");
    return a.getBoundingClientRect().height;
  });
  assert.ok(h >= 24, "link height " + h);
});

test("city: German-only quant panel declares its language", async () => {
  assert.equal(await city.getAttribute("#quantNode", "lang"), "de");
});

test("city: every control reachable with Tab has a name", async () => {
  const unnamed = await city.evaluate(() =>
    [...document.querySelectorAll("button,a[href],input,select,textarea")]
      .filter(
        (e) =>
          e.offsetParent !== null &&
          getComputedStyle(e).visibility !== "hidden" &&
          !(e.getAttribute("aria-label") || e.labels?.[0]?.innerText?.trim() || e.innerText?.trim() || e.title),
      )
      .map((e) => e.outerHTML.slice(0, 60)),
  );
  assert.deepEqual(unnamed, []);
});
