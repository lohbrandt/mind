// WCAG 2.2 AA helpers for city.html: names, states and keys that the scene code does not set itself.
// Kept apart from prototype.js so that file stays close to upstream. Everything here only adds attributes and listeners.
const $ = (id) => document.getElementById(id);

// 1. The 3D canvas is created at run time: name it as soon as it exists. The panel on the left is the DOM way to everything in it.
function nameScene() {
  const canvas = document.querySelector("#stage canvas");
  if (!canvas) return false;
  canvas.setAttribute("role", "img");
  canvas.setAttribute(
    "aria-label",
    "Mind City, 3D view of Madison Square. Search people and nodes in the panel on the left; control time and view with the buttons at the bottom.",
  );
  return true;
}
if (!nameScene()) {
  const stage = $("stage");
  const watch = new MutationObserver(() => {
    if (nameScene()) watch.disconnect();
  });
  watch.observe(stage, { childList: true });
}

// 2. Toggle buttons: aria-pressed follows the state. Pause and Jazz name their state in the label, so they get none.
const speeds = [...document.querySelectorAll("[data-speed]")];
const syncSpeeds = () => speeds.forEach((b) => b.setAttribute("aria-pressed", String(b.classList.contains("active"))));
syncSpeeds();
speeds.forEach((b) => new MutationObserver(syncSpeeds).observe(b, { attributes: true, attributeFilter: ["class"] }));
const labelsToggle = $("labelsToggle");
labelsToggle.setAttribute("aria-pressed", String($("labels").style.display !== "none"));
// Read after the scene's own click handler has run, whatever the order of registration.
labelsToggle.addEventListener("click", () =>
  setTimeout(() => labelsToggle.setAttribute("aria-pressed", String($("labels").style.display !== "none")), 0),
);

// 3. Quant tabs: tab pattern of the WAI-ARIA APG (roving tabindex, arrow keys, Home and End, automatic activation).
const tabList = document.querySelector(".qw-tabs");
const tabs = [...tabList.querySelectorAll("[data-qw-tab]")];
const panel = $("quantContent");
tabList.setAttribute("aria-label", "Quant sections");
panel.setAttribute("role", "tabpanel");
tabs.forEach((t) => {
  t.id = "qwtab-" + t.dataset.qwTab;
  t.setAttribute("aria-controls", "quantContent");
});
function syncTabs() {
  if (!tabs.some((t) => t.getAttribute("aria-selected") === "true")) tabs[0].setAttribute("aria-selected", "true");
  const current = tabs.find((t) => t.getAttribute("aria-selected") === "true");
  tabs.forEach((t) => {
    if (t.getAttribute("aria-selected") === null) t.setAttribute("aria-selected", "false");
    t.tabIndex = t === current ? 0 : -1;
  });
  panel.setAttribute("aria-labelledby", current.id);
}
syncTabs();
tabs.forEach((t) =>
  new MutationObserver(syncTabs).observe(t, { attributes: true, attributeFilter: ["aria-selected"] }),
);
tabList.addEventListener("keydown", (ev) => {
  const i = tabs.indexOf(document.activeElement);
  if (i < 0 || ev.altKey || ev.ctrlKey || ev.metaKey) return;
  const to = {
    ArrowRight: (i + 1) % tabs.length,
    ArrowLeft: (i - 1 + tabs.length) % tabs.length,
    Home: 0,
    End: tabs.length - 1,
  }[ev.key];
  if (to === undefined) return;
  ev.preventDefault();
  tabs[to].focus();
  tabs[to].click();
});

// 4. Selection announcement: the details panel is hidden until a place is picked, which live regions do not announce reliably.
// A region that always exists says the new title and text instead (polite, so it never interrupts).
const announce = $("a11yAnnounce");
let timer = 0;
function say() {
  clearTimeout(timer);
  timer = setTimeout(() => {
    if ($("detail").classList.contains("hidden")) return;
    const text = [$("detailKind").textContent, $("detailTitle").textContent, $("detailText").textContent]
      .map((s) => s.trim())
      .filter(Boolean)
      .join(". ");
    if (text) announce.textContent = text;
  }, 150);
}
const detailWatch = new MutationObserver(say);
detailWatch.observe($("detail"), { attributes: true, attributeFilter: ["class"] });
for (const id of ["detailKind", "detailTitle", "detailText"])
  detailWatch.observe($(id), { childList: true, characterData: true, subtree: true });
