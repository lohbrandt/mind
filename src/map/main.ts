import { answerOf } from '../core/answer.ts';
import {activityLabel} from '../core/activity-label.ts';
import { voxVocabulary, setVoxVocabulary, voxText } from '../core/vox-names.ts';
import { ANTHROPIC_MODELS } from '../core/anthropic-models.ts';
import type { BotMember } from '../core/model.ts';
import {stepSwarm,sharkPaceFactor,type SwarmPoint} from './belt-swarm.ts';
import { installVoiceChat } from './voice-chat.ts';
import {ensureNetwork,addLocalContact,localPeople,peerAnchor,approvedPeople} from '../core/network-sharing.ts';
import {spectrumSectors,primarySkill,skillColor,skillPosition,hasSkillPosition,setSkillPositions,recentActivity,spectrumKey} from '../core/skill-spectrum.ts';
import {extractLocal,validateNoteExtraction,type NoteExtraction} from '../core/connection-ai.ts';
import {topicClusters,people,searchPeople,contactPaths,saveObservation,closeness,requestMatches,shortestContactRoutes,contactRouteOptions,connectionExplanation,networkDistances,sectors} from '../core/connections.ts';
import { OWNER_ID, OWNER_ALIASES, OWNER, tr, getLang, setLang, setOwner } from '../core/i18n.ts';
import { Store } from '../ui/store.ts';
import { defaultUpdatePrompt, planeName, type GraphState, type GraphNode, type BranchPrompt, type BotMessage, type BestEntry } from '../core/model.ts';
import { nodeById, children, addChild, touch, ancestors, descendants, removeBranch, restoreBranch } from '../core/graph.ts';
import { taskMarkdown } from '../core/agents.ts';
import { SOURCE_CONNECTORS, sourceConnectors, type SourceConnector } from '../core/bot-routing.ts';
import { responsibleBot, standingPrompts, addStanding, removePrompt } from '../core/branches.ts';

const COL = 210;
const ROW = 44;
const PALETTE = ['#e4572e', '#2e86ab', '#f2a541', '#8e44ad', '#17a398', '#e83f6f', '#4a7c59', '#c08497'];
const NS = 'http://www.w3.org/2000/svg';

const store = new Store();
const pop = () => document.getElementById('pop')!;
const S = () => store.state;
const $ = (id: string) => document.getElementById(id)!;
const svg = $('map') as unknown as SVGSVGElement;
const vp = $('vp') as unknown as SVGGElement;

const view = { x: 60, y: 0, k: 1 };
const collapsed = new Set<string>();
/** orbit: phase key when a node turns with another ring than its own radius (overview: main branches follow their bots). */
let pos = new Map<string, { x: number; y: number; depth: number; ang?: number; a0?: number; r?: number; orbit?: number }>();
const LAYOUT_KEY = 'mind-layout';
let focusId: string | null = null;
const LINES_KEY = 'mind-lines';
let lineStyle: 'curve' | 'straight' | 'step' = (() => { try { return (localStorage.getItem(LINES_KEY) as 'curve' | 'straight' | 'step') || 'step'; } catch { return 'step'; } })();
let arcRing = 0, arcDepth = 0;
const arcNow = () => (mode === 'arc' || mode === 'circle') && !focusId;
type Mode = 'circle' | 'arc' | 'ltr';
let mode: Mode = (() => { try { const m = localStorage.getItem(LAYOUT_KEY) as Mode; return m === 'arc' || m === 'ltr' || m === 'circle' ? m : 'circle'; } catch { return 'circle'; } })();
const ROT_KEY = 'mind-rot';
let rot = (() => { try { return Number(localStorage.getItem(ROT_KEY)) || 0; } catch { return 0; } })();
const CONNECTION_ROT_KEY='mind-connections-rot';
let connectionRot=(()=>{try{return Number(localStorage.getItem(CONNECTION_ROT_KEY))||0;}catch{return 0;}})();
const PLANE_KEY = 'mind-plane';
let plane = (() => { try { return Number(localStorage.getItem(PLANE_KEY)) || 0; } catch { return 0; } })();
/** Plane 3 is the overview: Work ring, Life ring, then the contact rings of plane 2 moved outwards. */
const netPlane = () => plane === 2 || plane === 3;
const overview = () => plane === 3;
const planeView = () => !focusId && (netPlane() || mode === 'circle' || mode === 'arc');
const connectionsView = () => netPlane() && !focusId;
const connectionFocus = () => netPlane() && !!focusId;
let focusPath: string[] = [];
let requestRoute:{from:string;to:string;text:string;path?:string[]}|null=null;
let routeOptionCache:{s:GraphState;revision:number;from:string;to:string;paths:string[][]}|null=null;
function requestOptions(s:GraphState,from:string,to:string){
 if(requestRoute?.path&&requestRoute.from===from&&requestRoute.to===to)return [requestRoute.path];
 if(routeOptionCache?.s===s&&routeOptionCache.revision===s.revision&&routeOptionCache.from===from&&routeOptionCache.to===to)return routeOptionCache.paths;
 const paths=contactRouteOptions(s,from,to);routeOptionCache={s,revision:s.revision,from,to,paths};return paths;
}
let requestResults:{personId:string;requestId:string;matches:ReturnType<typeof requestMatches>}|null=null;
let returnView: {x:number;y:number;k:number} | null = null;
/** Plane of a node = plane of its main branch (direct child of the owner). */
function planeOf(s: GraphState, id: string): number {
  const r = root(s);
  if (id === r) return -1;
  let top = id;
  for (let e = s.edges.find((x) => x.primary && x.to === top); e && e.from !== r; e = s.edges.find((x) => x.primary && x.to === top)) top = e.from;
  return nodeById(s, top)?.plane ?? 0;
}
const BRIDGE_IDS = ['planer'];
function planeTotal(_s: GraphState) { return 4; }
function bridgeOnPlane(id: string, k: number) {
  return id === 'planer' && k < 2;
}
function sharedOnPlane(_s: GraphState, id: string) {
  return bridgeOnPlane(id, plane);
}
let sel: { kind: 'node' | 'edge'; id: string } | null = null;
let menuOpen = false;
let childInput = false;
interface RunLite { id: string; nodeId: string; from: string; threadId: string; status: string; runtime: string; model: string; steps?: { at: string; text: string }[] }
let liveRuns: RunLite[] = [];
const voiceThreads = new Set<string>();
let voiceBusy = false; // Claude voice is working → owner node spins green like a busy bot
const voiceHl = new Set<string>(); let voiceDim = false; // Claude's highlights (voice-chat.ts)
const spokenMsgs = new Set<string>();
const RUNTIMES = ['standard', 'claude', 'codex', 'test', 'chat', 'local'];

/** Display label for a task/run status (persisted values stay German). */
/** Locale for dates/numbers. */
const LOC = () => (getLang() === 'de' ? 'de-DE' : 'en-US');
const ST = (s: string) => (({ wartend: tr('wartend', 'waiting'), 'läuft': tr('läuft', 'running'), fertig: tr('fertig', 'done'), fehlgeschlagen: tr('fehlgeschlagen', 'failed') } as Record<string, string>)[s] ?? s);
const esc = (s: unknown) => String(s ?? '').replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]!);
function el<K extends keyof SVGElementTagNameMap>(tag: K, attrs: Record<string, string | number>, parent?: Element) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v));
  parent?.appendChild(e);
  return e;
}
function note(msg: string) {
  const n = $('note');
  n.textContent = msg;
  n.hidden = false;
  clearTimeout((n as unknown as { t: number }).t);
  (n as unknown as { t: number }).t = window.setTimeout(() => (n.hidden = true), 4000);
}

// ───────── Layout: tree left → right ─────────

function root(s: GraphState) {
  return s.nodes.find((n) => !s.edges.some((e) => e.primary && e.to === n.id))?.id ?? OWNER_ID;
}

function layout(s: GraphState) {
  if (connectionsView()) return layoutConnections(s);
  if (focusId && nodeById(s, focusId)) return layoutFocus(s, focusId);
  if (mode === 'arc' || mode === 'circle') return layoutArc(s, mode === 'circle');
  layoutLtr(s);
}

// Temporary focus layout; saved fold and layout settings remain untouched.
function layoutFocus(s: GraphState, id: string) {
  pos=new Map(); arcRing=0; arcDepth=0;
  if (netPlane()) {
    layoutConnections(s);
    const contacts=[...pos.keys()];
    const routes=requestRoute?requestOptions(s,requestRoute.from,requestRoute.to):[];
    focusPath=requestRoute?(routes[0]??[requestRoute.from,requestRoute.to]):(contactPaths(s,root(s),id,8)??[root(s),id]);
    const active=new Set(routes.length?routes.flat():focusPath);
    pos=new Map();
    if(routes.length){
      const main=routes[0];main.forEach((n,i)=>pos.set(n,{x:i*270,y:0,depth:i}));
      routes.slice(1).forEach((route,j)=>{
        const lane=(j%2===0?-1:1)*(Math.floor(j/2)+1)*120;
        route.forEach((n,i)=>{
          if(pos.has(n))return;
          // Interpolate between shared anchors so detours stay near their actual branching points.
          let a=i-1,b=i+1;
          while(a>=0&&!pos.has(route[a]))a--;
          while(b<route.length&&!pos.has(route[b]))b++;
          const left=pos.get(route[a])?.x??0,right=pos.get(route[b])?.x??(main.length-1)*270;
          pos.set(n,{x:left+(right-left)*(i-a)/(b-a),y:lane,depth:i});
        });
      });
    }else focusPath.forEach((n,i)=>pos.set(n,{x:i*270,y:0,depth:i}));
    const others=contacts.filter(n=>!active.has(n));
    const cols=Math.max(9,Math.ceil(focusPath.length*270/65));
    others.forEach((n,i)=>{
      const j=Math.floor(i/2), row=Math.floor(j/cols), col=j%cols;
      const x=(col/(cols-1))*Math.max(540,(focusPath.length-1)*270)-Math.max(0,(540-(focusPath.length-1)*270)/2);
      pos.set(n,{x,y:(i%2===0?-1:1)*((routes.length?Math.ceil((routes.length-1)/2)*120+95:110)+row*48),depth:2});
    });return;
  }
  focusPath=[...ancestors(s,id),id];
  const pathSet=new Set(focusPath);
  focusPath.forEach((n,i)=>pos.set(n,{x:i*270,y:0,depth:i}));
  let top=-115,bottom=115;
  const place=(n:string,d:number,sign:number):number=>{
    const kids=collapsed.has(n)||n==='netzwerken'?[]:children(s,n).filter(c=>!pathSet.has(c));
    let y:number;
    if(kids.length){const ys=kids.map(c=>place(c,d+1,sign));y=(ys[0]+ys[ys.length-1])/2;}
    else if(sign<0){y=top;top-=58;}else{y=bottom;bottom+=58;}
    pos.set(n,{x:d*270,y,depth:d});return y;
  };
  let k=0;
  focusPath.forEach((n,i)=>{for(const c of children(s,n).filter(c=>!pathSet.has(c)&&(i!==0||planeOf(s,c)===plane||mode==='ltr')))place(c,i+1,k++%2===0?-1:1);});
  for(const bridge of BRIDGE_IDS)if(bridgeOnPlane(bridge,plane)&&nodeById(s,bridge)&&!pos.has(bridge))place(bridge,1,1);
}
function renderConnectionFocus(s:GraphState,eg:Element,ng:Element){
  const routes=requestRoute?requestOptions(s,requestRoute.from,requestRoute.to):[contactPaths(s,root(s),focusId!,8)].filter((p):p is string[]=>!!p);
  const active=new Set(routes.length?routes.flat():focusPath),mainNodes=new Set(routes[0]??focusPath);
  const pair=(a:string,b:string)=>routes.some(route=>route.some((x,i)=>i>0&&((x===a&&route[i-1]===b)||(x===b&&route[i-1]===a))));
  for(const e of s.edges){
    if(e.primary||!['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type)||pair(e.from,e.to))continue;
    const a=pos.get(e.from),b=pos.get(e.to);if(!a||!b)continue;
    const g=el('g',{class:'edge dim connection-focus-context','data-edge':e.id,'data-connection-from':e.from,'data-connection-to':e.to},eg);
    const d='M'+a.x+','+a.y+' L'+b.x+','+b.y;
    el('path',{d,class:'line',stroke:'#8b8b8b','stroke-width':1.5,...(e.type==='HISTORISCHE_VERMITTLUNG'?{'stroke-dasharray':'5 5'}:{})},g);el('path',{d,class:'hit'},g);
  }
  const drawn=new Set<string>();
  for(const [routeIndex,route] of routes.entries())for(let i=1;i<route.length;i++){
    const from=route[i-1],to=route[i],a=pos.get(from)!,b=pos.get(to)!;
    if(!a||!b)continue;
    const key=[from,to].sort().join('|');if(drawn.has(key))continue;drawn.add(key);
    const e=s.edges.find(e=>!e.primary&&['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL'].includes(e.type)&&((e.from===from&&e.to===to)||(e.to===from&&e.from===to)));
    const label=e?.type==='FRIEND'?tr('Freundschaft','Friendship'):['VATER_VON','FAMILIE','EHE','ELTERNTEIL'].includes(e?.type??'')?tr('Familie','Family'):tr('kennt','knows');
    const color=routeIndex>0?'#a4a4a4':e?.type==='FRIEND'?'#e58b30':['VATER_VON','FAMILIE','EHE','ELTERNTEIL'].includes(e?.type??'')?'#8e66b5':'#468caa';
    const g=el('g',{class:'edge '+(routeIndex>0?'route-alternative-edge':'path'),'data-edge':e?.id??''},eg);
    const d='M'+a.x+','+a.y+' L'+b.x+','+b.y;
    el('path',{d,class:'line',stroke:color,'stroke-width':routeIndex>0?2.5:5,...(routeIndex>0?{'stroke-dasharray':'6 4'}:{})},g);el('path',{d,class:'hit'},g);
    el('text',{x:(a.x+b.x)/2,y:(a.y+b.y)/2+28,'text-anchor':'middle',class:'focus-relation-label'+(routeIndex>0?' alt-label':'')},eg).textContent=label;
  }
  const ordered=[...pos].sort(([a],[b])=>Number(active.has(a))-Number(active.has(b)));
  for(const [id,p] of ordered){
    const n=nodeById(s,id);if(!n)continue;
    const on=active.has(id), alternative=on&&!mainNodes.has(id), selected=sel?.kind==='node'&&sel.id===id;
    const g=el('g',{class:'node route-node'+(on?' route-active'+(alternative?' route-alternative-node':''):' dim route-background')+(id===focusId?' focus':'')+(selected?' on':''),'data-node':id,transform:'translate('+p.x+','+p.y+')'},ng);
    el('circle',{class:'dot',r:id===focusId?19:on?15:friendIds.has(id)?8:4},g);
    el('title',{},g).textContent=n.title;
    const t=el('text',{x:0,y:on?-30:-12,'text-anchor':'middle'},g);t.textContent=n.title;
    if(!on&&!friendIds.has(id))g.classList.add('route-quiet');
  }
  if(!routes.length)el('text',{x:135,y:55,'text-anchor':'middle',class:'focus-relation-label'},ng).textContent=tr('Kein bestätigter Beziehungspfad','No confirmed relationship path');
  updateConnectionHover();
}
/** Rotates the circle around the centre (circle view only); computes x/y from base angle + rot. */
function applyRotation(full = mode === 'circle') {
  for (const p of pos.values()) {
    if (p.a0 === undefined || p.r === undefined) continue;
    p.ang = p.a0 + (full ? rot : 0);
    p.x = p.r * Math.cos(p.ang); p.y = p.r * Math.sin(p.ang);
  }
}

function setRotation(r: number) {
  if (connectionsView()) {
    const next=((r%(2*Math.PI))+2*Math.PI)%(2*Math.PI),delta=orbitDelta(next-connectionRot);
    orbitFollow=null;connectionRot=next;orbitCamera+=delta;manualRotationOffset+=delta;
    try{localStorage.setItem(CONNECTION_ROT_KEY,String(connectionRot));}catch{}
    applyView(false);updateDial();return;
  }
  rot = ((r % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI);
  try { localStorage.setItem(ROT_KEY, String(rot)); } catch { /* */ }
  if (mode === 'circle' && !focusId) { applyRotation(true); render(); }
  updateDial();
}

function layoutLtr(s: GraphState) {
  pos = new Map();
  let leaf = 0;
  const visit = (id: string, depth: number): number => {
    const kids = collapsed.has(id) ? [] : children(s, id);
    let y: number;
    if (!kids.length) { y = leaf * ROW; leaf++; }
    else {
      const ys = kids.map((k) => visit(k, depth + 1));
      y = (ys[0] + ys[ys.length - 1]) / 2;
    }
    pos.set(id, { x: depth * COL, y, depth });
    return y;
  };
  visit(root(s), 0);
}

/**
 * Semicircle upwards: root bottom centre, each level a further arc. Each leaf gets enough angle
 * to keep ~SPACE px of spacing on its own arc (flat leaves need more angle).
 */
// Independent Connections layout; does not use the Work/Life layout or rotation.
const skillSectors = spectrumSectors;
/** Display name of a skill sector (the stored sector names are German data keys). */
const SECTOR_EN: Record<string, string> = { 'Handwerk & Technik': 'Crafts & engineering', 'Architektur & Design': 'Architecture & design', 'Kunst & Kultur': 'Art & culture', 'Bildung & Sprachen': 'Education & languages', 'Gesundheit': 'Health', 'Wissenschaft & Biotech': 'Science & biotech', 'Business & Investment': 'Business & investment', 'Recht & Beratung': 'Law & consulting', 'Politik & Gesellschaft': 'Politics & society', 'Sport & Leistungssport': 'Sport & competitive sport', 'Weitere / offen': 'Other / open' };
const sectorName = (x: string) => tr(x, SECTOR_EN[x] ?? x);
let connectionHits = new Set<string>();
let connectionHoverId:string|null=null;
// Batched belt points retain their exact displayed coordinates without individual DOM nodes.
const beltHitPoints=new Map<string,SwarmPoint>();
let swarmEnabled=false,swarmStrength=1;
const swarmBatches:{points:SwarmPoint[];paths:Element[]}[]=[];
function beltPath(points:SwarmPoint[]){
  return points.map(p=>{
    const angle=p.a+p.along/p.r,radius=p.r+p.across;
    return 'M'+(radius*Math.cos(angle)).toFixed(2)+','+(radius*Math.sin(angle)).toFixed(2)+'h.01';
  }).join('');
}
function animateBelt(dt:number){
  stepSwarm([...beltHitPoints.values()],orbitPhase,dt,swarmStrength);
  paintBelt();
}
function paintBelt(){
  for(const batch of swarmBatches){
    const d=beltPath(batch.points);
    for(const path of batch.paths)path.setAttribute('d',d);
  }
}
let hoverPointer:{x:number;y:number}|null=null;
let lastHoverScan=0;
function displayedPoint(id:string){
  const b=beltHitPoints.get(id);
  if(b){const a=b.a+b.along/b.r+(orbitPhase.get(b.orbit)??0),r=b.r+b.across;return {x:r*Math.cos(a),y:r*Math.sin(a)};}
  return pos.get(id);
}
function networkHit(x:number,y:number,target?:Element|null):string|null{
  const node=target?.closest('[data-node]')?.getAttribute('data-node');
  if(node&&pos.has(node))return node;
  const m=vp.getScreenCTM();if(!m)return null;
  const q=new DOMPoint(x,y).matrixTransform(m.inverse());
  let best:string|null=null,distance=Infinity;
  for(const [id,p] of pos){
    const q0=displayedPoint(id);if(!q0)continue;
    const d=Math.hypot(q.x-q0.x,q.y-q0.y)*view.k;
    const radius=beltHitPoints.has(id)?Math.max(7,6*view.k+3):Math.max(7,(id===root(S())?48:p.depth<=3||p.depth>=20?13:6)*view.k+3);
    if(d<=radius&&d<distance){distance=d;best=id;}
  }
  return best;
}
const hoverPredecessors=new Map<string,string>();
function paintHoverRoute(id:string|null){
  const edges=$('edges');
  let path=edges.querySelector<SVGPathElement>('.network-hover-route');
  if(!id||!indirectDistances.has(id)||!hoverPredecessors.has(id)){
    path?.remove();return;
  }
  const points=[];
  for(let current:string|undefined=id;current;current=hoverPredecessors.get(current)){
    const point=displayedPoint(current);
    if(!point){path?.remove();return;}
    points.push(point.x+','+point.y);
  }
  if(!path)path=el('path',{class:'network-hover-route'},edges) as SVGPathElement;
  path.setAttribute('d','M'+points.join(' L'));
}
function paintNetworkHover(){
  paintHoverRoute(connectionsView()?connectionHoverId:null);
  const ng=$('nodes');
  let g=ng.querySelector<SVGGElement>('.network-point-hover');
  if(!connectionsView()||!connectionHoverId||!pos.has(connectionHoverId)){g?.remove();return;}
  const id=connectionHoverId,p=displayedPoint(id),n=nodeById(S(),id);if(!p||!n){g?.remove();return;}
  if(!g){
    g=el('g',{class:'network-point-hover','pointer-events':'none'},ng) as SVGGElement;
    el('circle',{class:'point-hover-ring',r:9},g);
    el('text',{class:'point-hover-name',x:14,y:4},g);
  }
  g.setAttribute('data-hover-person',id);
  g.setAttribute('transform','translate('+p.x+','+p.y+') rotate('+(-cameraAngle()*180/Math.PI)+') scale('+(1/view.k)+')');
  const dot=ng.querySelector('#nodes [data-node="'+CSS.escape(id)+'"] .dot');
  const radius=Math.max(8,Number(dot?.getAttribute('r')??5)*view.k+3);
  g.querySelector('circle')?.setAttribute('r',String(radius));
  const t=g.querySelector('text')!;t.textContent=n.title;
  const q=cameraPoint(p.x,p.y),left=view.x+q.x*view.k>innerWidth-220;
  t.setAttribute('x',String((radius+6)*(left?-1:1)));t.setAttribute('text-anchor',left?'end':'start');
}
function setConnectionHover(id:string|null){
  if(id===connectionHoverId){paintNetworkHover();return;}
  if(connectionHoverId)document.querySelector('#nodes [data-node="'+CSS.escape(connectionHoverId)+'"]')?.classList.remove('pointer-hover');
  connectionHoverId=id;
  if(id)document.querySelector('#nodes [data-node="'+CSS.escape(id)+'"]')?.classList.add('pointer-hover');
  updateConnectionHover();paintNetworkHover();
}

// Independent, reversible orbital motion; no persisted graph/layout changes.
let orbitPlaying=false, orbitFrame=0, orbitLast=0, orbitFollow:string|null=null, orbitZoom=1;
const orbitPhase=new Map<number,number>();
const orbitSpeeds=[.125,.25,.5,1,2,4];
let orbitSpeedIndex=(()=>{try{const x=Number(localStorage.getItem('mind-orbit-speed')??2);return Number.isInteger(x)&&x>=0&&x<orbitSpeeds.length?x:2;}catch{return 2;}})();
function changeOrbitSpeed(delta:number){
  orbitSpeedIndex=Math.max(0,Math.min(orbitSpeeds.length-1,orbitSpeedIndex+delta));
  try{localStorage.setItem('mind-orbit-speed',String(orbitSpeedIndex));}catch{}
  orbitButton();
}
let orbitCamera=0, orbitFollowLeft=false,orbitTargetCamera=0,manualRotationOffset=0;
const orbitKey=(r:number)=>Math.round(r*1000)/1000;
const orbitRadii=()=>[...new Set([...pos.values()].filter(p=>p.depth&&p.r!==undefined).map(p=>p.orbit??orbitKey(p.r!)))].sort((a,b)=>a-b);
const orbitDelta=(a:number)=>Math.atan2(Math.sin(a),Math.cos(a));
const cameraAngle=()=>connectionsView()?orbitCamera:0;
function cameraPoint(x:number,y:number){const a=cameraAngle();return {x:x*Math.cos(a)-y*Math.sin(a),y:x*Math.sin(a)+y*Math.cos(a)};}
const labelSides=new Map<string,boolean>();
function labelLeft(id:string,a:number){if(id===orbitFollow)return orbitFollowLeft;const x=Math.cos(a+cameraAngle()),old=labelSides.get(id);const left=Math.abs(x)<.12&&old!==undefined?old:x<0;labelSides.set(id,left);return left;}
function orbitPosition(p:{x:number;y:number;depth:number;ang?:number;a0?:number;r?:number;orbit?:number}){
  if(!p.depth||p.a0===undefined||p.r===undefined)return;
  p.ang=p.a0+(orbitPhase.get(p.orbit??orbitKey(p.r))??0);
  p.x=p.r*Math.cos(p.ang);p.y=p.r*Math.sin(p.ang);
}
// Local satellite orbits are presentation-only, never alter contact closeness.
type SatellitePlan={anchor:string;ids:string[];rx:number;ry:number;phase:number;start:number};
let satellitePlans:SatellitePlan[]=[],satelliteTrail:string[]=[],satelliteMoving=false;
const satellitePoints=new Map<string,{x:number;y:number}>();
const satelliteMembers=()=>new Set(satellitePlans.flatMap(p=>p.ids));
function localOrbitPoint(c:{x:number;y:number},a:number,rx:number,ry:number,t:number){
  const x=rx*Math.cos(t),y=ry*Math.sin(t);return {x:c.x+x*Math.cos(a)-y*Math.sin(a),y:c.y+x*Math.sin(a)+y*Math.cos(a)};
}
function localOrbitCenter(c:{x:number;y:number},plan:SatellitePlan){
  const r=Math.hypot(c.x,c.y),offset=Math.min(165,r*.55),scale=r?offset/r:0;
  // A large eccentric orbit enclosing the entire iris; never a small detached circle.
  return {x:c.x*scale,y:c.y*scale,angle:0};
}
function syncSatellitePlan(s:GraphState){
  if(!connectionsView())return;
  const selected=sel?.kind==='node'&&pos.get(sel.id)?.depth?sel.id:null;
  let trail:string[]=[];
  if(selected){
    const prev=satelliteTrail.indexOf(selected),parent=satellitePlans.findIndex(p=>p.ids.includes(selected));
    trail=prev>=0?satelliteTrail.slice(0,prev+1):parent>=0?[...satelliteTrail.slice(0,parent+1),selected]:[selected];
    const relation=(a:string,b:string)=>s.edges.some(e=>!e.primary&&['FRIEND','KENNT','FAMILIE','EHE','ELTERNTEIL','VATER_VON'].includes(e.type)&&((e.from===a&&e.to===b)||(e.from===b&&e.to===a)));
    const chain=[root(s),...trail];
    // Never imply a direct connection when a point is selected from the belt.
    if(!chain.every((id,i)=>pos.has(id)&&(!i||relation(chain[i-1],id)))){
      const shortest=shortestContactRoutes(s,root(s),selected).find(p=>p.every(id=>pos.has(id)));
      trail=shortest?shortest.slice(1):[selected];
    }
  }
  const plans:SatellitePlan[]=[],used=new Set(trail);
  for(let i=0;i<trail.length;i++){
    const anchor=trail[i],next=trail[i+1];
    const ids=[...new Set(s.edges.filter(e=>!e.primary&&['FRIEND','KENNT','FAMILIE','EHE','ELTERNTEIL','VATER_VON','HISTORISCHE_VERMITTLUNG'].includes(e.type)&&(e.from===anchor||e.to===anchor)).map(e=>e.from===anchor?e.to:e.from).filter(id=>indirectDistances.has(id)&&pos.has(id)&&(id===next||!used.has(id))))].sort((a,b)=>nodeById(s,a)!.title.localeCompare(nodeById(s,b)!.title));
    if(!ids.length)continue;
    ids.forEach(id=>used.add(id));
    const prev=satellitePlans.find(p=>p.anchor===anchor),c=pos.get(anchor)!;
    ids.sort((a,b)=>(pos.get(a)?.a0??0)-(pos.get(b)?.a0??0)||a.localeCompare(b));
    const offset=Math.min(165,Math.hypot(c.x,c.y)*.55);
    const radius=Math.max(proximityRadii[3]+70+offset,indirectRadius(i+2)+offset*.45, ...ids.map(id=>pos.get(id)?.r??0));
    const start=prev?.start??Math.atan2(ids.reduce((v,id,j)=>v+Math.sin((pos.get(id)?.ang??0)-j*2*Math.PI/ids.length),0),ids.reduce((v,id,j)=>v+Math.cos((pos.get(id)?.ang??0)-j*2*Math.PI/ids.length),0));
    plans.push({anchor,ids,rx:radius,ry:radius,phase:prev?.phase??0,start});
  }
  const sig=(p:SatellitePlan[])=>p.map(x=>x.anchor+':'+x.ids.join(',')).join('|');
  const changed=sig(plans)!==sig(satellitePlans)||trail.join('|')!==satelliteTrail.join('|');
  satelliteTrail=trail;satellitePlans=plans;
  for(const p of plans)for(const id of p.ids)if(!satellitePoints.has(id)){const q=pos.get(id)!;satellitePoints.set(id,{x:q.x,y:q.y});}
  if(changed){satelliteMoving=true;ensureOrbitFrame();}
}
function applySatellitePositions(dt:number){
  const targets=new Map<string,{x:number;y:number}>();
  const ease=dt>0?1-Math.exp(-dt*6):0;
  let moving=false;
  const minR=proximityRadii[3]+46;
  for(const plan of satellitePlans){
    const anchor=pos.get(plan.anchor);if(!anchor)continue;
    const c=localOrbitCenter(anchor,plan);
    const planned=plan.ids.map((id,j)=>({id,q:localOrbitPoint(c,0,plan.rx,plan.ry,plan.start+plan.phase+j*2*Math.PI/plan.ids.length)}));
    for(const {id,q} of planned){
      const r=Math.hypot(q.x,q.y);if(r<minR&&r>0){q.x*=minR/r;q.y*=minR/r;}
      targets.set(id,q);
      const p=pos.get(id)!,old=satellitePoints.get(id)??{x:p.x,y:p.y};
      // Polar interpolation prevents shortcuts through the iris and abrupt collision pushes.
      const oldR=Math.hypot(old.x,old.y),oldA=Math.atan2(old.y,old.x),newR=Math.hypot(q.x,q.y),newA=Math.atan2(q.y,q.x);
      const rr=Math.max(minR,oldR+(newR-oldR)*ease),aa=oldA+orbitDelta(newA-oldA)*ease;
      old.x=rr*Math.cos(aa);old.y=rr*Math.sin(aa);
      const d=Math.hypot(q.x-old.x,q.y-old.y);if(d<.35){old.x=q.x;old.y=q.y;}else moving=true;
      satellitePoints.set(id,old);p.x=old.x;p.y=old.y;p.ang=Math.atan2(p.y,p.x);
    }
  }
  for(const [id,old] of satellitePoints){
    if(targets.has(id))continue;
    const p=pos.get(id);if(!p){satellitePoints.delete(id);continue;}
    const r0=Math.hypot(old.x,old.y),r1=Math.hypot(p.x,p.y),a0=Math.atan2(old.y,old.x),a1=Math.atan2(p.y,p.x);
    const rr=r0+(r1-r0)*ease,aa=a0+orbitDelta(a1-a0)*ease;old.x=rr*Math.cos(aa);old.y=rr*Math.sin(aa);
    if(Math.hypot(p.x-old.x,p.y-old.y)<.35){satellitePoints.delete(id);continue;}
    moving=true;p.x=old.x;p.y=old.y;p.ang=Math.atan2(p.y,p.x);
  }
  satelliteMoving=moving;
}
function satelliteGuide(){
  for(const guide of document.querySelectorAll('#edges [data-local-orbit]')){
    const plan=satellitePlans.find(p=>p.anchor===guide.getAttribute('data-local-orbit'));if(!plan)continue;
    const p=pos.get(plan.anchor);if(!p)continue;const c=localOrbitCenter(p,plan);
    guide.setAttribute('transform','translate('+c.x+','+c.y+') rotate('+c.angle*180/Math.PI+')');
  }
}
function orbitButton(){
  svg.classList.toggle('network-orbit-playing',orbitPlaying);
  for(const [id,disabled] of [['orbit-play',orbitPlaying],['orbit-pause',!orbitPlaying],['orbit-stop',false]] as const){
    const b=document.getElementById(id) as HTMLButtonElement|null;if(!b)continue;
    b.hidden=!connectionsView();b.disabled=disabled;
  }
  document.getElementById('orbit-play')?.setAttribute('aria-pressed',String(orbitPlaying));
  const controls=document.getElementById('orbit-speed-controls');if(controls)controls.hidden=!connectionsView();
  const speed=document.getElementById('orbit-speed-value');if(speed)speed.textContent=orbitSpeeds[orbitSpeedIndex].toLocaleString(getLang()==='de'?'de-DE':'en-US')+'×';
  for(const [id,disabled] of [['orbit-slower',orbitSpeedIndex===0],['orbit-faster',orbitSpeedIndex===orbitSpeeds.length-1]] as const){const b=document.getElementById(id) as HTMLButtonElement|null;if(b)b.disabled=disabled;}
}
function irisLabel(t:Element,phase:number){
  const a=Number(t.getAttribute('data-angle')),r=Number(t.getAttribute('data-label-radius'));
  if(t.classList.contains('legend-inside')){const flip=Math.sin(a+phase+cameraAngle())>0;t.setAttribute('transform','translate('+r*Math.cos(a)+','+r*Math.sin(a)+') rotate('+(a*180/Math.PI+90+(flip?180:0))+')');t.setAttribute('text-anchor','middle');return;}
  const left=Math.cos(a+phase+cameraAngle())<0;
  t.setAttribute('transform','translate('+r*Math.cos(a)+','+r*Math.sin(a)+') rotate('+(a*180/Math.PI+(left?180:0))+')');
  t.setAttribute('text-anchor',left?'end':'start');
}
function orbitUpdate(dt=0){
  for(const p of pos.values())orbitPosition(p);
  applySatellitePositions(dt);satelliteGuide();
  const members=satelliteMembers();
  for(const g of document.querySelectorAll('#nodes [data-node]')){
    const p=pos.get(g.getAttribute('data-node')!);if(!p||!p.depth)continue;
    g.setAttribute('transform','translate('+p.x+','+p.y+')');
    g.classList.toggle('local-satellite',members.has(g.getAttribute('data-node')!));
    if(!g.classList.contains('friend')&&!g.classList.contains('overview-node')&&!g.classList.contains('on')&&!g.classList.contains('pointer-hover')&&!g.classList.contains('match')&&!g.classList.contains('known-to-selection'))continue;
    if(g.classList.contains('known-to-selection'))continue;
    const t=g.querySelector('.connection-name'),dot=g.querySelector('.dot');
    if(t&&dot){const a=p.ang??0,left=labelLeft(g.getAttribute('data-node')!,a),r=Number(dot.getAttribute('r'))+5;
      t.setAttribute('x',String(left?-r:r));t.setAttribute('text-anchor',left?'end':'start');
      t.setAttribute('transform','rotate('+(a*180/Math.PI+(left?180:0))+')');}
  }
  for(const g of document.querySelectorAll('#edges [data-activity-node]')){const p=pos.get(g.getAttribute('data-activity-node')!);if(p)g.setAttribute('transform','rotate('+((p.ang??0)*180/Math.PI)+')');}
  for(const g of document.querySelectorAll('#edges [data-orbit-radius]')){if(g.classList.contains('iris-legend')&&!svg.classList.contains('network-legend-visible'))continue;const r=Number(g.getAttribute('data-orbit-radius'));const phase=orbitPhase.get(r)??0;g.setAttribute('transform','rotate('+(phase*180/Math.PI)+')');for(const t of g.querySelectorAll('[data-label-radius]'))irisLabel(t,phase);}
  for(const g of document.querySelectorAll('#edges [data-belt-radius]')){const r=Number(g.getAttribute('data-belt-radius'));g.setAttribute('transform','rotate('+((orbitPhase.get(r)??0)*180/Math.PI)+')');}
  updateOrbitEdges();
}
function updateHubRays(){
  if(orbitPlaying)return;
  for(const g of document.querySelectorAll('#edges .hub-rays:not([hidden])')){
    const p=pos.get(g.getAttribute('data-hub')!);if(!p)continue;
    g.setAttribute('transform','translate('+p.x+','+p.y+')');
    for(const ray of g.querySelectorAll('[data-ray-to]')){
      const q=pos.get(ray.getAttribute('data-ray-to')!);if(!q)continue;
      const dx=q.x-p.x,dy=q.y-p.y,d=Math.hypot(dx,dy);
      const strength=hubStrength(g.getAttribute('data-hub')!);
      const length=Math.min(d,40+strength*40);
      ray.setAttribute('transform','rotate('+Math.atan2(dy,dx)*180/Math.PI+') scale('+length/80+',1)');
    }
  }
}
function updateOrbitEdges(){
  for(const line of document.querySelectorAll('#edges [data-mind-peer]')){const p=pos.get(line.getAttribute('data-mind-peer')!);if(p){const l=Math.hypot(p.x,p.y)||1;line.setAttribute('d','M'+p.x/l*48+','+p.y/l*48+' L'+p.x+','+p.y);}}
  updateHubRays();
  for(const e of document.querySelectorAll('#edges [data-connection-from].connection-lit,#edges [data-connection-from].hub-secondary,#edges [data-connection-from].hub-overview')){
    const a=pos.get(e.getAttribute('data-connection-from')!),b=pos.get(e.getAttribute('data-connection-to')!);if(!a||!b)continue;
    if(e.matches('.connections-spoke')){
      const p=a.depth?a:b,l=Math.hypot(p.x,p.y)||1;
      e.setAttribute('d','M'+p.x/l*48+','+p.y/l*48+' L'+p.x/l*(l-11)+','+p.y/l*(l-11));
    }else{
      const d=e.querySelector('.indirect')?'M'+a.x+','+a.y+' L'+b.x+','+b.y:'M'+a.x+','+a.y+' Q'+(a.x+b.x)*.32+','+(a.y+b.y)*.32+' '+b.x+','+b.y;
      for(const path of e.querySelectorAll('path'))path.setAttribute('d',d);
    }
  }
}
function personWindowMaxHeight(){return Math.min(480,Math.floor(innerHeight*.48));}
function orbitFocusY(){return Math.min(innerHeight*.5,innerHeight-personWindowMaxHeight()-(innerWidth<=700?162:118));}
function orbitTick(now:number){
  orbitFrame=0;
  if(!connectionsView()){orbitPlaying=false;orbitFollow=null;orbitLast=0;orbitButton();return;}
  const dt=orbitLast?Math.min(.05,(now-orbitLast)/1000):1/60;orbitLast=now;
  if(orbitPlaying){
    const radii=orbitRadii();
    const increments=new Map<number,number>();
    radii.forEach((r,i)=>{
      const speed=(.012+.061*(i+1)/(radii.length+1))*(i%2?1:-1);
      const step=dt*speed*orbitSpeeds[orbitSpeedIndex];
      orbitPhase.set(r,((orbitPhase.get(r)??0)+step)%(2*Math.PI));
      increments.set(r,step);
    });
    // The belt has its own current even when its parent rings are rotating.
    if(swarmEnabled)for(const p of beltHitPoints.values())p.along-=(increments.get(p.orbit)??0)*p.r;
    satellitePlans.forEach((p,i)=>p.phase=(p.phase+dt*(i%2?-.22:.16)*orbitSpeeds[orbitSpeedIndex])%(2*Math.PI));
  }
  if(swarmEnabled)animateBelt(dt);
  if(orbitPlaying||satelliteMoving)orbitUpdate(dt);
  const p=orbitFollow&&sel?.kind==='node'&&sel.id===orbitFollow?pos.get(orbitFollow):undefined;
  if(p&&!drag&&!rotDrag){
    const ease=1-Math.exp(-dt*5);
    view.k+=(orbitZoom-view.k)*ease;
    orbitTargetCamera=-(p.ang??0)+(orbitFollowLeft?Math.PI:0);
    orbitCamera+=orbitDelta(orbitTargetCamera-orbitCamera)*ease;
    const q=cameraPoint(p.x,p.y);
    view.x+=(innerWidth*.5-q.x*view.k-view.x)*ease;
    view.y+=(orbitFocusY()-q.y*view.k-view.y)*ease;
    applyView(true);
  }else if(orbitPlaying||satelliteMoving||swarmEnabled){applyView(true);}
  const q=p?cameraPoint(p.x,p.y):null;
  const moving=!!p&&!!q&&(Math.abs(view.k-orbitZoom)>.001||Math.abs(orbitDelta(orbitTargetCamera-orbitCamera))>.001||Math.hypot(innerWidth*.5-q.x*view.k-view.x,orbitFocusY()-q.y*view.k-view.y)>.25);
  if(swarmEnabled||orbitPlaying||moving||satelliteMoving)orbitFrame=requestAnimationFrame(orbitTick);else orbitLast=0;
}
function ensureOrbitFrame(){if(!orbitFrame){orbitLast=0;orbitFrame=requestAnimationFrame(orbitTick);}}
function followOrbitNode(id:string){
  activeLabelOffsets.clear();
  if(!connectionsView()||!pos.get(id)?.depth)return;
  orbitFollowLeft=Math.cos((pos.get(id)?.ang??0)+orbitCamera)<0;
  orbitFollow=id;
  orbitTargetCamera=-(pos.get(id)?.ang??0)+(orbitFollowLeft?Math.PI:0);
  orbitZoom=Math.min(3,Math.max(.58,view.k*1.28));
  placePop(true);ensureOrbitFrame();
}
function installOrbit(){
  const make=(id:string,label:string,title:string,action:()=>void)=>{
    const b=document.createElement('button');b.id=id;b.type='button';b.textContent=label;b.title=title;b.setAttribute('aria-label',title);b.addEventListener('click',action);return b;
  };
  const play=make('orbit-play','▶',tr('Play – Ringe animieren (Leertaste)','Play – animate rings (space)'),()=>{orbitPlaying=true;orbitButton();ensureOrbitFrame();});
  const pause=make('orbit-pause','Ⅱ',tr('Pause – Position halten (Leertaste)','Pause – hold position (space)'),()=>{orbitPlaying=false;orbitButton();updateHubRays();placePop(true);});
  const stop=make('orbit-stop','■',tr('Stopp – Ausgangsposition','Stop – starting position'),()=>{
    orbitPlaying=false;orbitFollow=null;cancelAnimationFrame(orbitFrame);orbitFrame=0;orbitLast=0;orbitPhase.clear();orbitCamera=0;
    if(satelliteTrail.length||satellitePoints.size){sel=null;satellitePlans=[];satelliteTrail=[];satellitePoints.clear();satelliteMoving=false;}
    draw();fit();orbitButton();
  });
  $('hud').prepend(play,pause,stop);
  const speed=document.createElement('div');speed.id='orbit-speed-controls';
  const value=document.createElement('output');value.id='orbit-speed-value';value.setAttribute('aria-live','polite');value.title=tr('Rotationsgeschwindigkeit','Rotation speed');
  speed.append(make('orbit-slower','−',tr('Langsamer','Slower'),()=>changeOrbitSpeed(-1)),value,make('orbit-faster','+',tr('Schneller','Faster'),()=>changeOrbitSpeed(1)));
  const toggle=make('belt-swarm',tr('Schwarm','Swarm'),tr('Schwarmmodus','Swarm mode'),()=>{
    swarmEnabled=!swarmEnabled;
    toggle.setAttribute('aria-pressed',String(swarmEnabled));
    level.hidden=!swarmEnabled;
    if(swarmEnabled){
      ensureOrbitFrame();
    }else {
      for(const point of beltHitPoints.values()){
        point.along=point.across=point.velocity=point.radialVelocity=0;
      }
      paintBelt();applyView(false);
    }
  });
  toggle.setAttribute('aria-pressed','false');
  const level=document.createElement('select');
  level.setAttribute('aria-label',tr('Schwarmstärke','Swarm intensity'));
  for(const [label,value] of [[tr('Sanft','Gentle'),.5],[tr('Mittel','Medium'),1],[tr('Lebhaft','Lively'),1.8]] as const){
    level.add(new Option(label,String(value),false,value===swarmStrength));
  }
  level.hidden=true;
  level.onchange=()=>{swarmStrength=Number(level.value);};
  speed.append(toggle,level);
  document.body.appendChild(speed);
  addEventListener('keydown',ev=>{if(!connectionsView()||ev.metaKey||ev.ctrlKey||ev.altKey||(ev.target as HTMLElement|null)?.closest('input,textarea,select,[contenteditable],dialog'))return;
    if(ev.key==='-'||ev.key==='+'){ev.preventDefault();changeOrbitSpeed(ev.key==='+'?1:-1);}
    if(ev.code==='Space'||ev.key===' '){
      if(ev.defaultPrevented||!$('rules').hidden||!$('reader').hidden||!$('cockpit').hidden)return;
      if((ev.target as HTMLElement|null)?.closest('button:not(#orbit-play):not(#orbit-pause):not(#orbit-stop):not(#orbit-slower):not(#orbit-faster),a,[role=button],summary'))return;
      ev.preventDefault();if(ev.repeat)return;
      if(orbitPlaying)pause.click();else play.click();
    }
  });
  orbitButton();
}
const hubCounts=new Map<string,number>();
const hubNeighbours=new Map<string,Set<string>>();
function countHubs(s:GraphState){
  hubCounts.clear();hubNeighbours.clear();const owner=root(s),adj=hubNeighbours;
  for(const e of s.edges){if(e.primary||e.from===owner||e.to===owner||!pos.has(e.from)||!pos.has(e.to)||!['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type))continue;
    for(const [a,b] of [[e.from,e.to],[e.to,e.from]]){if(!adj.has(a))adj.set(a,new Set());adj.get(a)!.add(b);}
  }
  for(const [id,neighbours] of adj)hubCounts.set(id,neighbours.size);
}
const hubStrength=(id:string)=>Math.min(1,Math.log1p(Math.max(0,(hubCounts.get(id)??0)-2))/Math.log(19));
function updateConnectionHover(){
  const selected=sel?.kind==='node'&&sel.id!==root(S())?sel.id:null;
  const activeIds=[...new Set([connectionHoverId,selected].filter((id):id is string=>!!id&&id!==root(S())))];
  const known=new Set([...document.querySelectorAll('#nodes .known-to-selection')].map(g=>g.getAttribute('data-node')!));
  for(const g of document.querySelectorAll('#nodes .connection-person')){const id=g.getAttribute('data-node')!;g.classList.toggle('hub-in-focus',!!selected&&known.has(id)&&id!==selected&&hubStrength(id)>.25);g.classList.toggle('hub-selected',id===selected&&hubStrength(id)>.12);}
  for(const g of document.querySelectorAll('#edges .hub-rays')){
    const id=g.getAttribute('data-hub')!;
    const focused=!!selected&&(known.has(id)||id===selected);
    g.toggleAttribute('hidden',!!selected&&!focused);
    g.classList.toggle('hub-rays-focused',focused);
    g.classList.toggle('hub-rays-selected',id===selected);
    for(const stop of document.querySelectorAll('#hub-ray-gradient-'+CSS.escape(id)+' stop')){const original=stop.getAttribute('data-original-color')??stop.getAttribute('stop-color')??'#d5ac32';stop.setAttribute('data-original-color',original);stop.setAttribute('stop-color',focused?'#d5ac32':original);}
  }
  const selectedRoute=selected&&indirectDistances.has(selected)?contactPaths(S(),root(S()),selected,indirectDistances.get(selected)!):null;
  for(const edge of document.querySelectorAll('#edges [data-connection-from]')){
    const a=edge.getAttribute('data-connection-from'),b=edge.getAttribute('data-connection-to');
    const local=satellitePlans.some(p=>(p.anchor===a&&p.ids.includes(b??''))||(p.anchor===b&&p.ids.includes(a??'')));
    const chain=[root(S()),...satelliteTrail];
    const onChain=chain.some((id,i)=>i>0&&((id===a&&chain[i-1]===b)||(id===b&&chain[i-1]===a)));
    edge.classList.toggle('local-orbit-edge',local);edge.classList.toggle('orbit-chain',onChain);
    const active=activeIds.some(id=>id===a||id===b)||local||onChain;
    const onRoute=!!selectedRoute?.some((id,i)=>i>0&&((id===a&&selectedRoute[i-1]===b)||(id===b&&selectedRoute[i-1]===a)));
    // Two-hop focus: all edges incident to the selected person or their neighbours.
    const owner=root(S()),relation=edge.classList.contains('connections-relation');
    const primary=!!selected&&(a===selected||b===selected);
    const secondary=!!selected&&relation&&!primary&&!onChain&&(known.has(a??'')||known.has(b??''));
    const strength=Math.max(hubStrength(a??''),hubStrength(b??''));
    edge.classList.toggle('hub-secondary',secondary);
    edge.classList.toggle('network-gold',primary||secondary||onChain);
    edge.classList.toggle('hub-overview',!selected&&relation&&strength>0);
    edge.classList.toggle('connection-lit',active||onRoute||primary);
    (edge as SVGElement).style.setProperty('--hub-edge',(.035+.26*strength).toFixed(3));
    (edge as SVGElement).style.setProperty('--focus-edge',primary?'0.9':onChain?'0.85':'0.46');


  }
  if(connectionsView())updateOrbitEdges();
}
function installConnectionHover(){
  svg.addEventListener('pointermove',ev=>{
    if(!connectionsView()&&!connectionFocus())return;
    hoverPointer={x:ev.clientX,y:ev.clientY};
    if(drag||rotDrag){setConnectionHover(null);return;}
    const target=ev.target as Element;
    setConnectionHover(connectionsView()?networkHit(ev.clientX,ev.clientY,target):target.closest('[data-node]')?.getAttribute('data-node')??null);
  });
  svg.addEventListener('pointerleave',()=>{hoverPointer=null;setConnectionHover(null);});
}

let contactIds = new Set<string>(), friendIds = new Set<string>();
/** Contacts always open as a person card, bot or not; this set holds the contact bots currently shown as a bot window instead. */
const contactBotView = new Set<string>();
const showsProfile = (id: string) => netPlane() && id !== root(S()) && contactIds.has(id) && !(nodeById(S(), id)?.isBot && contactBotView.has(id));
let sectorArcs: {title:string; a:number; b:number}[] = [];
const proximityBase=[0,190,315,440];
const proximityRadii=[0,190,315,440,1050,1290];
// Overview only: contact rings move outwards by ringShift; Work and Life take the two inner rings.
// Work has two lanes: main branches close to the owner, their bots on the ring outside.
const OVERVIEW_SHIFT=290,OVERVIEW_RINGS=[215,340],OVERVIEW_TOP_R=108;
const overviewSlot=[0,0];
let ringShift=0;
const overviewIds=new Map<string,{ring:number;top:boolean}>();
let indirectDistances=new Map<string,number>();
let indirectRings:number[]=[];
function indirectRadius(depth:number){return 520+ringShift+90*Math.log2(Math.max(1,depth-1));}
const proximityBands=[0,0,0,0,54,76];
const proximityNames=()=>['',tr('Innerster Kreis','Inner circle'),tr('Freunde','Friends'),tr('Äußerer Freundeskreis','Outer circle of friends'),tr('Bekannte','Acquaintances'),tr('Business / weitere','Business / other')];
let spectrumPending=false;
const spectrumTried=new Set<string>();
function updateMissingSpectrum(s:GraphState){
  if(spectrumPending)return;
  const missing=new Map<string,{sector:string;label:string}>();
  for(const n of people(s)){const p=primarySkill(n);if(!p.label)continue;const key=spectrumKey(p.sector,p.label);if(!hasSkillPosition(p.sector,p.label)&&!spectrumTried.has(key))missing.set(key,{sector:p.sector,label:p.label});}
  if(!missing.size)return;
  const batch=[...missing.values()].slice(0,300);
  spectrumPending=true;
  fetch('/api/skill-spectrum',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(batch)}).then(async r=>{if(!r.ok)throw Error('Embedding unavailable');const data=await r.json();if(!Array.isArray(data))throw Error('Embedding unavailable');setSkillPositions(data);for(const x of batch)spectrumTried.add(spectrumKey(x.sector,x.label));if(connectionsView())draw();}).catch(()=>{for(const x of batch)spectrumTried.add(spectrumKey(x.sector,x.label));}).finally(()=>{spectrumPending=false;});
}
function layoutConnections(s: GraphState) {
  updateMissingSpectrum(s);
  pos = new Map();
  const r = root(s);
  ringShift=overview()?OVERVIEW_SHIFT:0;
  for(const k of [1,2,3])proximityRadii[k]=proximityBase[k]+ringShift;
  friendIds = new Set(children(s,'freunde').filter(id=>id!=='geburtstage'));
  contactIds = new Set();
  const visit = (id:string) => {
    if (id==='geburtstage' || id==='dienste-organisationen') return;
    const kids=children(s,id);
    const n=nodeById(s,id);if(n&&(!kids.length||n.type==='Person'))contactIds.add(id);
    kids.forEach(visit);
  };
  for(const c of children(s,'netzwerken')) visit(c);
  for(const n of s.nodes)if(n.remote?.network&&!(n.remote.origId==='netzwerken'&&peerAnchor(s,n.remote.peerId??'')))contactIds.add(n.id);
  hoverPredecessors.clear();
  const distances=networkDistances(s,r,hoverPredecessors);
  indirectDistances=new Map();
  for(const id of contactIds){
    const n=nodeById(s,id),d=distances.get(id);
    if(d!==undefined&&d>=2&&(n?.connectionVia||closeness(s,id)>=4))indirectDistances.set(id,d);
    else if(n?.remote?.network&&n.remote.origId!=='netzwerken')indirectDistances.set(id,Math.max(2,d??2));
  }
  // Distances 2,3,4,... occupy their own yellow rings, between friends and gray contacts.
  const maxDepth=Math.max(4,...indirectDistances.values());
  indirectRings=Array.from({length:maxDepth-1},(_,i)=>i+2);
  proximityRadii[4]=indirectRadius(maxDepth)+70;
  proximityRadii[5]=proximityRadii[4]+85;
  const rings=new Map([...contactIds].map(id=>[id,indirectDistances.has(id)?10+indirectDistances.get(id)!:closeness(s,id)]));
  const allRings=[1,2,3,...indirectRings.map(d=>10+d),4,5];
  const radius=(ring:number)=>ring>=12?indirectRadius(ring-10):proximityRadii[ring];
  const groups=skillSectors.map(title=>({title,ids:[...contactIds].filter(id=>{
    const n=nodeById(s,id);const sector=n?primarySkill(n).sector:undefined;
    return (sector&&skillSectors.includes(sector)?sector:'Weitere / offen')===title;
  })}));
  const weights=groups.map(g=>Math.max(.18,...allRings.map(ring=>{
    const count=g.ids.filter(id=>rings.get(id)===ring).length;
    return count*(ring<=3?42:ring>=12?24:16)/(radius(ring)*(ring<=3?1:ring>=12?2:5));
  })));
  const total=weights.reduce((a,b)=>a+b,0);
  const ringLanes=new Map(allRings.map(ring=>[ring,ring<=3?1:Math.max(1,...groups.map((g,i)=>Math.min(ring>=12?3:7,Math.ceil(g.ids.filter(id=>rings.get(id)===ring).length/Math.max(1,(2*Math.PI*weights[i]/total)*radius(ring)/(ring>=12?24:16))))))]));
  if(manualRotationOffset){
    const a=manualRotationOffset,co=Math.cos(a),si=Math.sin(a);
    for(const p of satellitePoints.values()){const x=p.x*co-p.y*si,y=p.x*si+p.y*co;p.x=x;p.y=y;}
    for(const p of satellitePlans)p.start+=a;
    orbitCamera-=a;manualRotationOffset=0;
  }
  let start=-Math.PI/2+connectionRot;
  sectorArcs=[];pos.set(r,{x:0,y:0,depth:0,r:0});
  groups.forEach((g,i)=>{
    const end=start+2*Math.PI*weights[i]/total;
    sectorArcs.push({title:g.title,a:start,b:end});
    for(const ring of allRings){
      const ids=g.ids.filter(id=>rings.get(id)===ring).sort((a,b)=>primarySkill(nodeById(s,a)!).position-primarySkill(nodeById(s,b)!).position||nodeById(s,a)!.title.localeCompare(nodeById(s,b)!.title));
      const n=ids.length,rr0=radius(ring),band=ring>=12?Math.min(36,(indirectRadius(ring-9)-indirectRadius(ring-10))*.8):proximityBands[ring];
      const lanes=ringLanes.get(ring)??1;
      ids.forEach((id,j)=>{
        const lane=j%lanes,row=Math.floor(j/lanes),rows=Math.ceil(n/lanes);
        const ang=start+(end-start)*(.035+.93*(row+.5+(lane%2)*.12)/Math.max(1,rows));
        const rr=rr0+(lanes===1?0:(lane/(lanes-1)-.5)*band);
        pos.set(id,{x:rr*Math.cos(ang),y:rr*Math.sin(ang),depth:ring,ang,r:rr,a0:ang});
      });
    }
    start=end;
  });
  overviewIds.clear();
  if(overview())OVERVIEW_RINGS.forEach((rr,k)=>{
    // Main branches of the plane in tree order, each with the bots working below it.
    const groups=children(s,r).filter(c=>c!=='netzwerken'&&(nodeById(s,c)?.plane??0)===k).map(top=>({top,bots:descendants(s,top).filter(d=>nodeById(s,d)?.isBot)}));
    const lanes=k===0,width=(g:{bots:string[]})=>lanes?Math.max(1,g.bots.length):1+g.bots.length;
    const slots=Math.max(1,groups.reduce((a,g)=>a+width(g),0)),key=orbitKey(rr);
    overviewSlot[k]=2*Math.PI/slots;
    const put=(id:string,radius:number,slot:number,top:boolean)=>{
      const ang=-Math.PI/2+connectionRot+2*Math.PI*slot/slots;
      pos.set(id,{x:radius*Math.cos(ang),y:radius*Math.sin(ang),depth:20+k,ang,r:radius,a0:ang,orbit:key});
      overviewIds.set(id,{ring:k,top});
    };
    // Inner lane: main branches evenly spaced, turned so that each sits as close as possible to its own bots.
    const mids:number[]=[];let at=0;for(const g of groups){mids.push(at+width(g)/2);at+=width(g);}
    const even=slots/Math.max(1,groups.length);
    const turn=Math.atan2(mids.reduce((a,m,i)=>a+Math.sin(2*Math.PI*(m-i*even)/slots),0),mids.reduce((a,m,i)=>a+Math.cos(2*Math.PI*(m-i*even)/slots),0))*slots/(2*Math.PI);
    let j=0,gi=0;
    for(const g of groups){
      if(lanes){put(g.top,OVERVIEW_TOP_R,gi++*even+turn,true);g.bots.forEach((b,i)=>put(b,rr,j+i+.5,false));}
      else{put(g.top,rr,j+.5,true);g.bots.forEach((b,i)=>put(b,rr,j+i+1.5,false));}
      j+=width(g);
    }
  });
  for(const p of pos.values())orbitPosition(p);
  syncSatellitePlan(s);applySatellitePositions(0);
  arcRing=0;arcDepth=0;
}
function renderConnections(s:GraphState,eg:Element,ng:Element) {
  const n0=(id:string)=>nodeById(s,id)?.title??id;
  countHubs(s);
  const r=root(s);
  const radial=(rr:number,a:number)=>[rr*Math.cos(a),rr*Math.sin(a)];
  const maxR=Math.max(proximityRadii[5]+proximityBands[5]/2,...[...pos.values()].map(p=>p.r??0))+34;
  for(let ring=1;ring<=5;ring++){
    const rr=proximityRadii[ring];
    el('circle',{cx:0,cy:0,r:rr,class:'proximity-ring ring-'+ring,'data-proximity-ring':ring},eg);
  }
  // Indirect degree remains data, not a visible ring guide.
  const allRadii=orbitRadii();
  // Static, restrained iris: no moving translucent image layers or fibres.
  const iris=el('g',{class:'iris-simple','pointer-events':'none'},eg);
  const inner=124+ringShift,outer=proximityRadii[3]+12;
  OVERVIEW_RINGS.forEach((rr,k)=>{
    if(!overview())return;
    el('circle',{cx:0,cy:0,r:rr,class:'proximity-ring overview-ring overview-ring-'+k},eg);
    const phase=orbitPhase.get(orbitKey(rr))??0,lg=el('g',{'data-orbit-radius':orbitKey(rr),class:'overview-ring-legend',transform:'rotate('+(phase*180/Math.PI)+')','pointer-events':'none'},eg);
    const t=el('text',{class:'overview-ring-label legend-inside','data-angle':-Math.PI/2+connectionRot,'data-label-radius':k===0?OVERVIEW_TOP_R-27:rr-32,y:3},lg);t.textContent=planeName(s,k);irisLabel(t,phase);
    // One arc per main branch brackets the bots that work below it; a spoke ties it to the branch.
    const ring=[...overviewIds].filter(([,v])=>v.ring===k),half=overviewSlot[k]*.42,ar=rr-17;
    ring.forEach(([id,v],j)=>{
      if(!v.top)return;
      let last=j;while(last+1<ring.length&&!ring[last+1][1].top)last++;
      if(last===j)return;
      const a=(pos.get(ring[j+1][0])?.a0??0)-half,b=(pos.get(ring[last][0])?.a0??0)+half,color=branchColor(s,id);
      const arc=el('path',{class:'overview-group',d:'M'+radial(ar,a).join(',')+' A'+ar+','+ar+' 0 '+(b-a>Math.PI?1:0)+' 1 '+radial(ar,b).join(','),stroke:color},lg);
      el('title',{},arc).textContent=n0(id)+' · '+(last-j)+' Bots';
      const top=pos.get(id);
      if(k===0&&top?.a0!==undefined)el('path',{class:'overview-group spoke',d:'M'+radial(OVERVIEW_TOP_R+15,top.a0).join(',')+' L'+radial(ar,(a+b)/2).join(','),stroke:color},lg);
    });
  });
  sectorArcs.forEach(sect=>{
    const a=sect.a+.005,b=sect.b-.005;if(b<=a)return;
    const large=b-a>Math.PI?1:0;
    const d='M'+radial(outer,a).join(',')+' A'+outer+','+outer+' 0 '+large+' 1 '+radial(outer,b).join(',')+' L'+radial(inner,b).join(',')+' A'+inner+','+inner+' 0 '+large+' 0 '+radial(inner,a).join(',')+' Z';
    el('path',{d,fill:skillColor(sect.title,.5,true),'fill-opacity':.11,class:'iris-sector'},iris);
  });
  // A thin, saturated outer legend tracks the outermost contact lane, not the iris.
  const lastR=allRadii.at(-1)??maxR,legendR=maxR+4,legendPhase=orbitPhase.get(lastR)??0;
  const legend=el('g',{'data-orbit-radius':lastR,class:'iris-legend',transform:'rotate('+(legendPhase*180/Math.PI)+')','pointer-events':'none'},eg);
  sectorArcs.forEach((sect,j)=>{
    const a=sect.a+.003,b=sect.b-.003;if(b<=a)return;
    const slices=5;for(let k=0;k<slices;k++){const x=a+(b-a)*k/slices,y=a+(b-a)*(k+1)/slices+.0001;el('path',{d:'M'+radial(legendR,x).join(',')+' A'+legendR+','+legendR+' 0 0 1 '+radial(legendR,y).join(','),stroke:skillColor(sect.title,(k+.5)/slices),class:'iris-legend-stripe'},legend);}
    const mid=(sect.a+sect.b)/2,t=el('text',{class:'connections-sector-label legend-inside','data-angle':mid,'data-label-radius':legendR-30,y:4},legend);t.textContent=sectorName(sect.title);irisLabel(t,legendPhase);
  });
  // The pale central iris opening masks activity fibres.
  const innerActivity=el('g',{class:'activity-inner-layer','pointer-events':'none'},eg);
  // Recent documented activity, independent of radial closeness. Spikes track the contact angle.
  for(const [id,p] of pos){
    if(!p.depth||overviewIds.has(id))continue;
    const n=nodeById(s,id)!;const activity=recentActivity(n);
    if(activity.score<.08)continue;
    const sk=primarySkill(n),color=skillColor(sk.sector,sk.position);
    const angle=(p.ang??0)*180/Math.PI;
    const g=el('g',{'data-activity-node':id,transform:'rotate('+angle+')','pointer-events':'none'},p.depth>3?eg:innerActivity);
    const defs=el('defs',{},g),gid='activity-'+id;
    if(p.depth>3){
      // External activity is a neutral signal, not a relationship edge.
      const end=(p.r??0)-10,start=Math.max(proximityRadii[3]+24,end-95-activity.score*95);
      if(end<=start)continue;
      const grad=el('linearGradient',{id:gid,gradientUnits:'userSpaceOnUse',x1:start,y1:0,x2:end,y2:0},defs);
      for(const [offset,opacity] of [[0,0],[.55,.24],[1,.75]])el('stop',{offset,'stop-color':'#858b90','stop-opacity':opacity},grad);
      el('path',{d:'M'+start+',0 L'+end+',0',stroke:'url(#'+gid+')','stroke-width':1.25,'stroke-linecap':'round',opacity:.35+.45*activity.score,class:'activity-external'},g);
    }else{
      // Rounded outer root, fine inward-pointing tip; length encodes activity, not closeness.
      const base=(p.r??proximityRadii[3])+12+activity.score*12,tip=18+ringShift;
      const width=1+activity.score*2.6;
      const grad=el('linearGradient',{id:gid,gradientUnits:'userSpaceOnUse',x1:tip,y1:0,x2:base,y2:0},defs);
      for(const [offset,opacity] of [[0,0],[(106+ringShift-tip)/(base-tip),0],[(125+ringShift-tip)/(base-tip),.25],[(156+ringShift-tip)/(base-tip),.72],[1,.76]])el('stop',{offset:Math.max(0,Math.min(1,offset)),'stop-color':color,'stop-opacity':opacity},grad);
      el('path',{d:'M'+tip+',0 Q'+(base-45)+','+(-width*.65)+' '+(base-5)+','+(-width)+' Q'+base+','+(-width)+' '+base+',0 Q'+base+','+width+' '+(base-5)+','+width+' Q'+(base-45)+','+(width*.65)+' '+tip+',0 Z',fill:'url(#'+gid+')',opacity:.18+.66*activity.score,class:'activity-spike'},g);
    }
  }
  for(const plan of satellitePlans){
    const guide=el('ellipse',{'data-local-orbit':plan.anchor,rx:plan.rx,ry:plan.ry,class:'local-orbit-guide','pointer-events':'none'},eg);
    const p=pos.get(plan.anchor);if(p){const c=localOrbitCenter(p,plan);guide.setAttribute('transform','translate('+c.x+','+c.y+') rotate('+c.angle*180/Math.PI+')');}
  }
  // Keep the full network visible, but prioritize the selected person's documented neighbours.
  const selected=sel?.kind==='node'&&sel.id!==r?sel.id:null;
  const known=new Set<string>();
  if(selected)for(const e of s.edges){
    if(e.primary||!['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type))continue;
    if(e.from===selected)known.add(e.to);else if(e.to===selected)known.add(e.from);
  }
  const revealed=new Set<string>([...known,...satelliteTrail,...connectionHits,...(selected?[selected]:[])]);
  const chain=[r,...satelliteTrail];
  const onChain=(a:string,b:string)=>chain.some((id,i)=>i>0&&((id===a&&chain[i-1]===b)||(id===b&&chain[i-1]===a)));
  const visibleEdge=(a:string,b:string)=>!!selected&&(a===selected||b===selected||onChain(a,b));
  // The belt is batched by orbital radius and approximate hue. Unrevealed indirect
  // contacts require no individual DOM nodes, labels, hit areas or relationship paths.
  const previous=swarmEnabled?new Map(beltHitPoints):null;
  beltHitPoints.clear();swarmBatches.length=0;
  const batches=new Map<string,{r:number;color:string;strong:boolean;shark:boolean;points:SwarmPoint[]}>();
  for(const [id,p] of pos){
    if(!indirectDistances.has(id)||revealed.has(id)||p.r===undefined||p.a0===undefined)continue;
    const n=nodeById(s,id)!,sk=primarySkill(n),color=skillColor(sk.sector,Math.round(sk.position*3)/3);
    const strong=hubStrength(id)>.25,shark=(hubCounts.get(id)??0)>=12,radius=orbitKey(p.r),key=[radius,color,strong,shark].join('|');
    const batch=batches.get(key)??{r:radius,color,strong,shark,points:[]};
    const rr=p.r;
    const old=previous?.get(id);
    const point={id,paceFactor:shark?sharkPaceFactor(id):1,contacts:hubNeighbours.get(id),leader:old?.leader,r:rr,a:p.a0,orbit:radius,hue:color.startsWith('hsl(')?parseFloat(color.slice(4))*Math.PI/180:null,
      shark,along:old?.along??0,across:old?.across??0,velocity:old?.velocity??0,radialVelocity:old?.radialVelocity??0};
    beltHitPoints.set(id,point);
    batch.points.push(point);batches.set(key,batch);
  }
  const belt=el('g',{class:'asteroid-belt','pointer-events':'none'},eg);
  for(const batch of batches.values()){
    const g=el('g',{'data-belt-radius':batch.r,transform:'rotate('+((orbitPhase.get(batch.r)??0)*180/Math.PI)+')','data-belt-count':batch.points.length},belt);
    const d=beltPath(batch.points);
    if(batch.strong)el('path',{d,fill:'none',stroke:batch.color,'stroke-width':batch.shark?24:19,'stroke-opacity':.19,'stroke-linecap':'round'},g);
    el('path',{d,fill:'none',stroke:batch.color,'stroke-width':batch.shark?17:batch.strong?12:10,'stroke-opacity':batch.strong?.95:.72,'stroke-linecap':'round'},g);
    swarmBatches.push({points:batch.points,paths:Array.from(g.children)});
  }
  if(swarmEnabled)ensureOrbitFrame();
  // Blue dashed Mind links are distinct from personal relationship edges.
  for(const [id,p] of pos){const n=nodeById(s,id);if(!n?.connectionMind||id===r)continue;
    const l=Math.hypot(p.x,p.y)||1;
    const line=el('path',{class:'mind-peer-line','data-mind-peer':id,d:'M'+p.x/l*48+','+p.y/l*48+' L'+p.x+','+p.y,'pointer-events':'none'},eg);
    el('title',{},line).textContent=n.connectionMind.name+(n.connectionMind.peerId?' · Mind link':' · Mind link pending');
  }
  // Only actual personal relations to the owner; hidden at overview scale.
  for(const e of s.edges){
    if(e.primary||!['FRIEND','KENNT','FAMILIE','EHE','ELTERNTEIL','VATER_VON'].includes(e.type)||!(e.from===r||e.to===r))continue;
    const id=e.from===r?e.to:e.from,p=pos.get(id);if(!p||!visibleEdge(r,id)||(nodeById(s,id)?.connectionMind&&!onChain(r,id)))continue;
    const l=Math.hypot(p.x,p.y)||1,begin=48,end=l-11;
    el('path',{d:'M'+p.x/l*begin+','+p.y/l*begin+' L'+p.x/l*end+','+p.y/l*end,class:'connections-spoke friend owner-route-only','data-connection-from':r,'data-connection-to':id},eg);
  }
  for(const e of s.edges){
    if(e.primary||e.from===r||e.to===r||!['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type))continue;
    if(!visibleEdge(e.from,e.to))continue;
    const a=pos.get(e.from),b=pos.get(e.to);if(!a||!b)continue;
    const indirect=indirectDistances.has(e.from)||indirectDistances.has(e.to);
    const mx=(a.x+b.x)*.32,my=(a.y+b.y)*.32;
    const g=el('g',{'data-edge':e.id,class:'connections-relation','data-connection-from':e.from,'data-connection-to':e.to},eg);
    const d=indirect?'M'+a.x+','+a.y+' L'+b.x+','+b.y:'M'+a.x+','+a.y+' Q'+mx+','+my+' '+b.x+','+b.y;
    el('path',{d,class:indirect?'indirect':e.type==='HISTORISCHE_VERMITTLUNG'?'historical':['VATER_VON','FAMILIE','EHE','ELTERNTEIL'].includes(e.type)?'family':'knows'},g);
    el('path',{d,class:'hit'},g);
    el('title',{},g).textContent=(nodeById(s,e.from)?.title??e.from)+' · '+(e.type==='HISTORISCHE_VERMITTLUNG'?tr('historische Kontaktvermittlung','historical introduction'):e.type==='VATER_VON'?tr('Vater von','father of'):e.type==='EHE'?tr('verheiratet','married'):e.type==='ELTERNTEIL'?tr('Elternteil von','parent of'):e.type==='FAMILIE'?tr('Familie','family'):tr('kennt','knows'))+' · '+(nodeById(s,e.to)?.title??e.to);
  }
  for(const line of eg.querySelectorAll('.mind-peer-line'))eg.appendChild(line);
  const rayDefs=el('defs',{},eg);
  const commonGlow=el('radialGradient',{id:'friend-glow-shared'},rayDefs);
  for(const [offset,opacity] of [[0,.72],[.63,.72],[.79,.4],[1,0]])el('stop',{offset,'stop-color':'#fff4a0','stop-opacity':opacity},commonGlow);
  const hubGlow=el('radialGradient',{id:'hub-glow-shared'},rayDefs);
  for(const [offset,opacity] of [[0,.5],[.4,.28],[.72,.09],[1,0]])el('stop',{offset,'stop-color':'#f4d957','stop-opacity':opacity},hubGlow);
  const measure=document.createElement('canvas').getContext('2d')!;measure.font='600 9px system-ui';
  const ordered=[...pos].filter(([id])=>!indirectDistances.has(id)||revealed.has(id)).sort(([a],[b])=>Number(friendIds.has(a)||a===r||!!nodeById(s,a)?.connectionHighlight||!!nodeById(s,a)?.connectionVia)-Number(friendIds.has(b)||b===r||!!nodeById(s,b)?.connectionHighlight||!!nodeById(s,b)?.connectionVia));
  for(const [id,p] of ordered){
    const ov=overviewIds.get(id);
    if(ov){
      // Work and Life nodes keep their normal popup; only the placement follows the ring.
      const n=nodeById(s,id)!,rad=ov.top?13:6.5,busy=!!n.isBot&&liveRuns.some(x=>x.nodeId===id&&x.status==='läuft');
      const g=el('g',{class:'node overview-node overview-'+ov.ring+(ov.top?' top':'')+(n.isBot?' bot':'')+(busy?' busy':'')+(n.blocker?' blocked':'')+(sel?.kind==='node'&&sel.id===id?' on':'')+(connectionHoverId===id?' pointer-hover':''),'data-node':id,transform:'translate('+p.x+','+p.y+')'},ng);
      if(busy)el('circle',{class:'overview-busy',r:rad+4.5},g);
      el('circle',{class:'dot',r:rad},g);
      el('title',{},g).textContent=n.title+' · '+planeName(s,ov.ring)+(n.isBot?' · Bot':'')+(busy?' · '+tr('läuft','running'):'')+(n.blocker?' · '+tr('wartet auf dich','needs you'):'');
      const ang=p.ang??0,left=labelLeft(id,ang);
      el('text',{class:'connection-name',x:left?-rad-5:rad+5,y:4,'text-anchor':left?'end':'start',transform:'rotate('+(ang*180/Math.PI+(left?180:0))+')'},g).textContent=n.title.length>28?n.title.slice(0,27).trimEnd()+'…':n.title;
      continue;
    }
    const n=nodeById(s,id)!; const own=id===r,degree=indirectDistances.get(id),friend=!own&&p.depth<=3&&!degree,marked=!friend&&(!!degree||!!n.connectionHighlight);
    const g=el('g',{class:'node connection-person '+(own?'owner':marked?'indirect':friend?'friend':'other')+(!own&&!marked?' proximity-'+p.depth:'')+(connectionHits.has(id)?' match':'')+(n.isBot&&!own?' contact-bot':'')+(sel?.kind==='node'&&sel.id===id?' on':''),'data-node':id,...(degree?{'data-indirect-degree':degree}:!own&&!marked?{'data-proximity':p.depth}:{}),transform:'translate('+p.x+','+p.y+')'},ng);
    const rad=own?48:degree?6:marked?7:friend?(p.depth===1?10.4:p.depth===2?8.8:7.2):4;
    const skill=primarySkill(n),color=skillColor(skill.sector,skill.position);
    const outside=!own&&(!!degree||p.depth>3);
    if(friend&&!own){
      el('circle',{class:'friend-halo',r:rad+7,fill:'url(#friend-glow-shared)','pointer-events':'none'},g);
    }
    if(!own){
      const strength=hubStrength(id),count=hubCounts.get(id)??0;g.setAttribute('data-contact-count',String(count));
      if(strength>.12){
        el('circle',{class:'hub-halo',r:rad+5+strength*13,fill:'url(#hub-glow-shared)',opacity:.22+strength*.6,'pointer-events':'none'},g);
        g.setAttribute('style','--hub-strength:'+strength.toFixed(3));
      }
    }
    el('circle',{class:'dot'+(outside?' sector-dot':''),r:rad,...(outside?{style:'--sector-color:'+color}: {})},g);
    const title=el('title',{},g);title.textContent=n.title+(!own?' · '+(hubCounts.get(id)??0)+tr(' dokumentierte weitere Kontakte',' further documented contacts'):'')+(degree?' · '+degree+tr(' Verbindungen entfernt',' connections away'):!own&&!marked?' · '+proximityNames()[p.depth]:'')+(n.connectionSkills?.length?' · '+n.connectionSkills.map(k=>k.label).join(', '):'');
    const ang=p.ang??0,left=labelLeft(id,ang),deg=ang*180/Math.PI+(left?180:0);
    const t=el('text',{class:'connection-name',x:own?0:left?-rad-5:rad+5,y:own?0:4,'text-anchor':own?'middle':left?'end':'start',transform:own?'':'rotate('+deg+')'},g);
    t.textContent=own?(n.title.trim()[0]??"M").toUpperCase():n.title;
    if(friend&&!own){const width=measure.measureText(n.title).width;const limit=p.depth===3?112:98;const fs=Math.min(9,9*limit/Math.max(1,width));t.setAttribute('style','--quiet-font:'+fs.toFixed(2)+'px');}
    if(degree)g.classList.add('network-indirect');
    if(selected){if(id===selected||known.has(id)||satelliteTrail.includes(id))g.classList.add('known-to-selection');else g.classList.add('outside-selection');}
    if(satelliteMembers().has(id))g.classList.add('local-satellite');
    if(connectionHoverId===id)g.classList.add('pointer-hover');
    if(!own&&sel?.kind==='node'&&sel.id===id&&!n.remote){
      // One click from the person itself: mail, WhatsApp, SMS, call as a ring around the selected contact.
      const ring=el('g',{class:'zs reach-ring',transform:'rotate('+(-cameraAngle()*180/Math.PI)+')'},g),c=n.connectionContact??{};
      ([['mail','✉','E-Mail',c.email],['whatsapp','◔','WhatsApp',c.phone],['sms','▭','SMS',c.phone],['call','✆',tr('Anrufen','Call'),c.phone],['linkedin','in','LinkedIn',c.linkedin]] as [string,string,string,string|undefined][]).forEach(([kind,icon,label,value],i)=>{
        const a=(-150+i*40)*Math.PI/180,b=el('g',{class:'reach-btn'+(value?'':' empty'),'data-reach':kind,'data-reach-id':id,transform:'translate('+34*Math.cos(a)+','+34*Math.sin(a)+')'},ring);
        el('circle',{r:11},b);el('text',{y:4,'text-anchor':'middle'},b).textContent=icon;el('title',{},b).textContent=label+(value?' · '+value:' – '+tr('noch nichts hinterlegt','nothing stored yet'));
      });
    }
  }
  updateConnectionHover();paintNetworkHover();
}
function installNetworkManager(){
 const b=document.createElement('button');b.id='network-manager-btn';b.textContent=tr('Netzwerk','Network');$('hud').prepend(b);
 const panel=document.createElement('dialog');panel.id='network-manager';document.body.appendChild(panel);
 const paint=async()=>{
  const response=await fetch('/api/hub/contacts').then(r=>r.json()).catch(()=>({contacts:[],shares:[],error:'Offline'}));
  const peers:NonNullable<typeof hubContacts>=response.contacts??[];
  const contacts=localPeople(S()).filter(n=>n.type==='Person').sort((a,b)=>a.title.localeCompare(b.title));
  const shared=(response.shares??[]).find((x:any)=>x.own&&x.rootId==='netzwerken');
  const selectedPeers=new Set<string>(shared?.memberIds??[]);
  panel.innerHTML='<header><strong>'+tr('Mein Netzwerk','My network')+'</strong><button data-net="close">×</button></header><section><h3>'+tr('Kontakt anlegen','Add contact')+'</h3><input id="net-name" placeholder="'+tr('Name','Name')+'"><input id="net-skill" placeholder="'+tr('Beruf / Kompetenz','Profession / skill')+'"><select id="net-sector">'+skillSectors.map(x=>'<option>'+esc(x)+'</option>').join('')+'</select><select id="net-degree"><option value="1">1 · close</option><option value="2" selected>2 · friends</option><option value="3">3 · extended friends</option><option value="4">4 · acquaintances</option><option value="5">5 · business</option></select><button data-net="add">'+tr('Hinzufügen','Add')+'</button></section><section><h3>'+tr('Mind-Verbindung zuordnen','Link a peer Mind')+'</h3><select id="net-local"><option value="">— '+tr('Kontakt','Contact')+' —</option>'+contacts.map(n=>'<option value="'+esc(n.id)+'">'+esc(n.title)+'</option>').join('')+'</select><select id="net-peer"><option value="">— Mind —</option>'+peers.map(p=>'<option value="'+esc(p.id)+'">'+esc(p.name)+(p.online?' · online':' · offline')+'</option>').join('')+'</select><button data-net="bind">'+tr('Zuordnen','Link')+'</button></section><section><h3>'+tr('Netzwerk freigeben','Share network')+'</h3><p>'+tr('Nur ausgewählte Kontakte mit Name, Kompetenz und ihren Verbindungen. Keine privaten Notizen, Dateien oder Nachrichten. Empfänger können nur lesen.','Only selected contacts, names, skills and connections. No private notes, files or messages. Recipients can only read.')+'</p><div>'+peers.map(p=>'<label><input type="checkbox" data-net-peer="'+esc(p.id)+'" '+(selectedPeers.has(p.id)?'checked':'')+'> '+esc(p.name)+'</label>').join(' ')+'</div><input id="net-filter" placeholder="'+tr('Kontakte filtern','Filter contacts')+'"><div class="net-people">'+contacts.map(n=>'<label data-net-name="'+esc(n.title.toLowerCase())+'"><input type="checkbox" data-net-person="'+esc(n.id)+'" '+(n.connectionShare?'checked':'')+'> '+esc(n.title)+'</label>').join('')+'</div><button data-net="share">'+tr('Auswahl speichern und teilen','Save selection and share')+'</button><p class="hint">'+tr('Keine Auswahl von Empfängern = Freigabe beenden.','No recipients selected = stop sharing.')+'</p></section><div id="net-status" role="status"></div>';
  panel.querySelector('#net-filter')?.addEventListener('input',e=>{const q=(e.target as HTMLInputElement).value.toLowerCase();for(const label of panel.querySelectorAll<HTMLElement>('[data-net-name]'))label.hidden=!(label.dataset.netName??'').includes(q);});
  panel.onclick=async e=>{
   const action=(e.target as HTMLElement).closest<HTMLElement>('[data-net]')?.dataset.net;if(!action)return;
   const val=(id:string)=>(panel.querySelector('#'+id) as HTMLInputElement|HTMLSelectElement)?.value.trim()??'';
   const status=panel.querySelector('#net-status')!;
   try{
    if(action==='close'){panel.close();return;}
    if(action==='add'){const name=val('net-name');if(!name)return;addLocalContact(S(),name.slice(0,160),val('net-skill').slice(0,160),val('net-sector'),Number(val('net-degree')) as 1|2|3|4|5);store.save();await store.saveNow();if(store.dirty||store.conflict)throw Error('Save failed');draw();await paint();return;}
    if(action==='bind'){const n=nodeById(S(),val('net-local')),p=peers.find(x=>x.id===val('net-peer'));if(!n||n.remote||!p)return;for(const x of localPeople(S()))if(x.connectionMind?.peerId===p.id&&x.id!==n.id)delete x.connectionMind;n.connectionMind={name:p.name,peerId:p.id};store.save();await store.saveNow();if(store.dirty||store.conflict)throw Error('Save failed');await fetch('/api/hub/sync',{method:'POST'});await refresh(true);await paint();return;}
    if(action==='share'){
     if(response.error)throw Error(response.error);
     const ids=[...panel.querySelectorAll<HTMLInputElement>('[data-net-peer]:checked')].map(x=>x.dataset.netPeer!);
     const people=new Set([...panel.querySelectorAll<HTMLInputElement>('[data-net-person]:checked')].map(x=>x.dataset.netPerson!));
     if(!confirm(tr('Diese Auswahl mit den markierten Minds teilen?','Share this selection with the checked Minds?')))return;
     await store.saveNow();if(store.dirty||store.conflict)throw Error('Save failed');
     const res=await fetch('/api/network-share',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({mindIds:ids,personIds:[...people]})});
     const result=await res.json();if(!res.ok)throw Error(result.error??'Share failed');
     status.textContent=tr('Freigabe gespeichert','Sharing saved')+' · '+result.contacts+' contacts · '+result.recipients+' Minds';
     await refresh(true);return;
    }
   }catch(err){status.textContent=String(err);}
  };
 };
 b.onclick=()=>{if(!panel.open)panel.showModal();void paint();};
}
function installConnectionTools(){
 const panel=document.createElement('section');panel.id='connection-tools';panel.hidden=true;
 panel.innerHTML='<div class="ct-head"><b>Connections</b><button type="button" id="ct-toggle">'+tr('Text erfassen','Capture text')+'</button></div><input id="ct-search" aria-label="'+tr('Person oder Thema suchen','Search person or topic')+'" placeholder="'+tr('Person oder Thema suchen …','Search person or topic …')+'"><div id="ct-results"></div><div id="ct-form" hidden><textarea id="ct-text" rows="4" aria-label="'+tr('Neue Beobachtung','New observation')+'" placeholder="'+tr('Neue Beobachtung, z. B. Lukas kennt Friedrich und war in Panama','New observation, e.g. Lukas knows Friedrich and was in Panama')+'"></textarea><button id="ct-ai">'+tr('Lokal mit KI analysieren','Analyse locally with AI')+'</button><button id="ct-analyze">'+tr('Wortcluster','Word clusters')+'</button><small id="ct-ai-status"></small><select id="ct-person" aria-label="'+tr('Person','Person')+'"></select><input id="ct-new" aria-label="'+tr('Neue Person (Name)','New person (name)')+'" placeholder="'+tr('Oder neue Person (Name)','Or new person (name)')+'"><textarea id="ct-labels" rows="2" aria-label="'+tr('Themen','Topics')+'" placeholder="'+tr('Themen, durch Komma getrennt','Topics, separated by commas')+'"></textarea><select id="ct-other" aria-label="'+tr('Beziehung zu','Related to')+'"></select><select id="ct-relation" aria-label="'+tr('Art der Beziehung','Kind of relationship')+'"><option value="KENNT">'+tr('kennt','knows')+'</option><option value="VATER_VON">'+tr('Vater von','father of')+'</option></select><button id="ct-save">'+tr('Geprüfte Angaben speichern','Save checked details')+'</button><small>'+tr('KI- und Wortcluster-Vorschläge bitte prüfen. Gespeichert wird erst nach Bestätigung.','Please check AI and word-cluster suggestions. Nothing is saved until you confirm.')+'</small></div>';
 document.body.appendChild(panel);
 const legend=document.createElement('div');legend.className='proximity-legend';legend.innerHTML=proximityNames().slice(1).map((name,i)=>(i===3?'<span><i class="proximity-key key-indirect">2+</i>'+tr('Indirekte Kontakte · Skill-Farbe','Indirect contacts · skill colour')+'</span>':'')+'<span><i class="proximity-key key-'+(i+1)+'">'+(i+1)+'</i>'+name+'</span>').join('');panel.appendChild(legend);
 const get=(id:string)=>panel.querySelector('#'+id)!;
 const val=(id:string)=>(get(id) as HTMLInputElement).value;
 const options=()=>{for(const id of ['ct-person','ct-other']){const select=get(id) as HTMLSelectElement;const old=select.value;select.replaceChildren(new Option(id==='ct-person'?tr('Person auswählen','Select person'):tr('Keine zusätzliche Beziehung','No additional relationship'),''));for(const n of people(S()).sort((a,b)=>a.title.localeCompare(b.title)))select.add(new Option(n.title,n.id));select.value=old;}};
 get('ct-toggle').addEventListener('click',()=>{const form=get('ct-form') as HTMLElement;form.hidden=!form.hidden;if(!form.hidden)options();});
 get('ct-analyze').addEventListener('click',()=>{options();const raw=val('ct-text');const clusters=topicClusters(raw);(get('ct-labels') as HTMLTextAreaElement).value=clusters.flat().slice(0,16).join(', ');const matches=people(S()).filter(n=>raw.toLowerCase().includes(n.title.toLowerCase()));if(matches.length===1)(get('ct-person') as HTMLSelectElement).value=matches[0].id;});
 get('ct-ai').addEventListener('click',async()=>{
  const button=get('ct-ai') as HTMLButtonElement,status=get('ct-ai-status');
  const raw=val('ct-text');if(!raw.trim())return;
  button.disabled=true;status.textContent=tr('Lokale KI analysiert …','Local AI is analysing …');
  try{
   const x=await extractLocal(raw);
   if(raw!==val('ct-text')){status.textContent=tr('Text wurde geändert – erneut analysieren.','Text was changed – analyse again.');return;}
   options();
   const resolve=(name:string)=>{if(!name.trim())return '';const ps=people(S());const exact=ps.filter(n=>n.title.toLowerCase()===name.toLowerCase());if(exact.length===1)return exact[0].id;const prefix=ps.filter(n=>n.title.toLowerCase().startsWith(name.toLowerCase()+' '));return prefix.length===1?prefix[0].id:'';};
   (get('ct-person') as HTMLSelectElement).value=resolve(x.person);
   (get('ct-new') as HTMLInputElement).value=val('ct-person')?'':x.person;
   (get('ct-labels') as HTMLTextAreaElement).value=x.topics.join(', ');
   (get('ct-other') as HTMLSelectElement).value=resolve(x.relatedPerson);
   (get('ct-relation') as HTMLSelectElement).value=x.relation||'KENNT';
   status.textContent=tr('Vorschlag prüfen','Check the suggestion')+(x.relatedPerson&&!val('ct-other')?tr(' · Beziehungspartner nicht eindeutig: ',' · related person is ambiguous: ')+x.relatedPerson:'')+'.';
  }catch(e){status.textContent=tr('Lokale KI noch nicht verfügbar: ','Local AI not available yet: ')+String(e)+tr('. Wortcluster bleiben nutzbar.','. Word clusters remain usable.');}
  finally{button.disabled=false;}
 });
 get('ct-save').addEventListener('click',async()=>{try{const raw=val('ct-text');const id=saveObservation(S(),val('ct-person'),val('ct-new'),raw,val('ct-labels').split(','),val('ct-other'),val('ct-relation'));await store.saveNow();if(store.conflict){note(tr('Speicherkonflikt – bitte neu laden.','Save conflict – please reload.'));return;}options();sel={kind:'node',id};draw();note(tr('Beobachtung gespeichert','Observation saved'));}catch(e){note(String(e));}});
 get('ct-search').addEventListener('input',()=>{const q=val('ct-search');const hits=searchPeople(S(),q);connectionHits=new Set(hits.map(h=>h.id));const results=get('ct-results');results.replaceChildren();for(const h of hits.slice(0,10)){const b=document.createElement('button');const path=contactPaths(S(),root(S()),h.id);b.textContent=h.title+(path?' · '+path.map(id=>nodeById(S(),id)?.title??id).join(' → '):'');b.addEventListener('click',()=>setFocus(h.id));results.append(b);}draw();});
}
function layoutArc(s: GraphState, full = false) {
  pos = new Map();
  // Clear semicircle (180° … 360°). Each node gets a sector; children split it by their number of
  // leaves, with a minimum share for small branches.
  const A0 = full ? 0 : Math.PI, A1 = 2 * Math.PI;
  const rid = root(s);
  const bridgeIds = BRIDGE_IDS.filter(id => bridgeOnPlane(id, plane) && nodeById(s, id) && planeOf(s, id) !== plane);
  const kidsOf = (id: string): string[] => (collapsed.has(id) || (id === 'netzwerken' && !netPlane()) ? [] : id === rid ? [...children(s, id).filter((c) => (nodeById(s, c)?.plane ?? 0) === plane), ...bridgeIds] : children(s, id));
  const leafCount = new Map<string, number>();
  let maxDepth = 1;
  const count = (id: string, d: number): number => {
    maxDepth = Math.max(maxDepth, d);
    const k = kidsOf(id);
    const n = k.length ? k.reduce((a, c) => a + count(c, d + 1), 0) : 1;
    leafCount.set(id, n);
    return n;
  };
  count(root(s), 0);
  const leaves = leafCount.get(root(s)) ?? 1;
  // more spacing between the levels (zones)
  const ring = Math.min(300, Math.max(200, (leaves * 34) / Math.PI / Math.max(2, maxDepth - 1)));
  const stagger = new Map<string, number>(); // leaf nodes alternate inside/outside within their zone
  const place = (id: string, d: number, a: number, b: number) => {
    const ang = d === 0 ? 1.5 * Math.PI : (a + b) / 2;
    const r = d * ring;
    pos.set(id, { x: r * Math.cos(ang), y: r * Math.sin(ang), depth: d, ang });
    const k = kidsOf(id);
    if (!k.length) return;
    const minW = Math.max(1, 0.06 * leaves); // small branches: minimum share of the arc
    const w = k.map((c) => Math.max(leafCount.get(c) ?? 1, minW * (d === 0 ? 1.8 : 0.8)));
    const tot = w.reduce((x, y) => x + y, 0);
    let cur = a;
    let li = 0;
    k.forEach((c, i) => {
      const span = ((b - a) * w[i]) / tot;
      if (!kidsOf(c).length) stagger.set(c, (li++ % 2) * 0.3);
      place(c, d + 1, cur, cur + span); cur += span;
    });
  };
  place(root(s), 0, A0, A1);
  // Semicircle: stretch outermost nodes onto the baseline; circle: full circumference, rotatable
  const angs = [...pos.values()].filter((p) => p.depth > 0).map((p) => p.ang!);
  if (!angs.length) angs.push(0);
  const lo = Math.min(...angs), hi = Math.max(...angs);
  for (const [id, p] of pos) {
    if (p.depth === 0) { p.r = 0; p.a0 = p.ang; continue; }
    if (!full && hi > lo) p.ang = A0 + ((p.ang! - lo) / (hi - lo)) * (A1 - A0);
    p.a0 = p.ang;
    p.r = (p.depth + (stagger.get(id) ?? 0)) * ring;
  }
  applyRotation(full);
  arcRing = ring; arcDepth = maxDepth;
}

/** Colour per branch: main branch (level 1), fanned out by level 2 under a single main branch. */
function branchColor(s: GraphState, id: string): string {
  const r = root(s);
  const path: string[] = [];
  let cur: string | undefined = id;
  while (cur && cur !== r) {
    path.unshift(cur);
    cur = s.edges.find((e) => e.primary && e.to === cur)?.from;
  }
  const top = children(s, r);
  const l1 = path[0];
  const l2 = path[1];
  const key = l2 ? `${l1}/${l2}` : l1;
  const keys = top.flatMap((t) => [t, ...children(s, t).map((c) => `${t}/${c}`)]);
  return PALETTE[Math.max(0, keys.indexOf(key)) % PALETTE.length];
}

function curve(a: { x: number; y: number; ang?: number }, b: { x: number; y: number; ang?: number }) {
  if (lineStyle === 'straight') return `M${a.x},${a.y} L${b.x},${b.y}`;
  if (arcNow() && b.ang !== undefined) {
    const ra = Math.hypot(a.x, a.y), rb = Math.hypot(b.x, b.y), rm = (ra + rb) / 2;
    const aa = ra < 1 ? b.ang : (a.ang ?? b.ang);
    if (lineStyle === 'step') {
      // radially outwards, along the ring, radially to the node
      const p1 = { x: rm * Math.cos(aa), y: rm * Math.sin(aa) }, p2 = { x: rm * Math.cos(b.ang), y: rm * Math.sin(b.ang) };
      let dd = b.ang - aa; while (dd > Math.PI) dd -= 2 * Math.PI; while (dd < -Math.PI) dd += 2 * Math.PI;
      const sweep = dd > 0 ? 1 : 0;
      return ra < 1 ? `M${a.x},${a.y} L${p2.x},${p2.y} L${b.x},${b.y}` : `M${a.x},${a.y} L${p1.x},${p1.y} A${rm},${rm} 0 0 ${sweep} ${p2.x},${p2.y} L${b.x},${b.y}`;
    }
    return `M${a.x},${a.y} C${rm * Math.cos(aa)},${rm * Math.sin(aa)} ${rm * Math.cos(b.ang)},${rm * Math.sin(b.ang)} ${b.x},${b.y}`;
  }
  if (lineStyle === 'step') { const mx = (a.x + b.x) / 2; return `M${a.x},${a.y} H${mx} V${b.y} H${b.x}`; }
  const mx = (a.x + b.x) / 2;
  return `M${a.x},${a.y} C${mx},${a.y} ${mx},${b.y} ${b.x},${b.y}`;
}

// ───────── Drawing ─────────

function draw() {
  layout(S());
  render();
  updatePlaneBtn();
}

function render() {
  const s = S();
  const pathSet = focusId ? new Set(focusPath) : null;
  const eg = $('edges');
  const ng = $('nodes');
  eg.replaceChildren();
  ng.replaceChildren();
  if(connectionFocus()){renderConnectionFocus(s,eg,ng);applyView(false);renderPop();return;}
  if (connectionsView()) { renderConnections(s,eg,ng); applyView(false); renderPop(); return; }
  if (arcNow() && arcRing) {
    // faint guides: baseline and semicircle rings per level
    // zones: one softly tinted half-ring band per level, alternating light/lighter; plus the baseline
    for (let d = 1; d <= arcDepth; d++) {
      const r1 = (d - 0.35) * arcRing, r2 = (d + 0.5) * arcRing;
      if (mode === 'circle') {
        el('path', { class: `zone ${d % 2 ? 'odd' : 'even'}`, 'fill-rule': 'evenodd', d: `M${-r2},0 a${r2},${r2} 0 1 0 ${2 * r2},0 a${r2},${r2} 0 1 0 ${-2 * r2},0 M${-r1},0 a${r1},${r1} 0 1 0 ${2 * r1},0 a${r1},${r1} 0 1 0 ${-2 * r1},0` }, eg);
      } else el('path', { class: `zone ${d % 2 ? 'odd' : 'even'}`, d: `M${-r2},0 A${r2},${r2} 0 0 1 ${r2},0 L${r1},0 A${r1},${r1} 0 0 0 ${-r1},0 Z` }, eg);
    }
    if (mode !== 'circle') { const R = arcRing * (arcDepth + 0.5); el('path', { class: 'guide', d: `M${-R},0 L${R},0` }, eg); }
  }
  const r = root(s);
  if (planeView()) {
    for (const id of BRIDGE_IDS.filter(id => planeOf(s, id) !== plane && pos.has(id))) {
      const b = pos.get(id)!;
      if (!s.edges.some(e => e.primary && e.from === r && e.to === id)) el('path', { class: 'xlink', d: 'M0,0 L' + b.x + ',' + b.y }, eg);
    }
    // other planes stand perpendicular to this one: seen from the side as a line through the owner
    const other = [0, 1, 2, 3].filter(k => k !== plane);
    if (other.length) {
      const R = Math.max(arcRing * (arcDepth + 0.5), 260);
      el('path', { class: 'planeaxis', d: mode === 'circle' ? `M0,${-R} L0,${R}` : `M0,0 L0,${-R}` }, eg);
      other.forEach((k, i) => {
        const lb = el('text', { class: 'planelabel', x: 8, y: -R + 14 + i * 20, 'data-plane': k }, eg) as SVGTextElement;
        lb.textContent = planeName(s, k);
      });
    }
  }

  for (const e of s.edges) {
    if (planeView() && netPlane() && (e.primary || e.type === 'FRIEND')) continue;
    const a = pos.get(e.from), b = pos.get(e.to);
    if (!a || !b) continue;
    if (!e.primary) {
      if (planeView() && netPlane()) {
        if (!['KENNT', 'VATER_VON'].includes(e.type)) continue;
        const d = `M${a.x},${a.y} Q0,0 ${b.x},${b.y}`;
        const path = el('path', { d, fill: 'none', stroke: e.type === 'VATER_VON' ? '#8e66b5' : '#468caa', 'stroke-width': 2.4, 'stroke-opacity': .85 }, eg);
        el('title', {}, path).textContent = (nodeById(s, e.from)?.title ?? e.from) + ' · ' + (e.type === 'VATER_VON' ? tr('Vater von', 'father of') : tr('kennt', 'knows')) + ' · ' + (nodeById(s, e.to)?.title ?? e.to);
      } else if (!['FRIEND', 'KENNT', 'VATER_VON', 'HISTORISCHE_VERMITTLUNG'].includes(e.type)) {
        el('path', { class: `xlink${pathSet ? ' dim' : ''}`, d: curve(a, b) }, eg);
      }
      continue;
    }
    const g = el('g', { class: `edge${sel?.kind === 'edge' && sel.id === e.id ? ' on' : ''}${pathSet ? (pathSet.has(e.from) && pathSet.has(e.to) ? ' path' : ' dim') : ''}`, 'data-edge': e.id }, eg);
    let d: string;
    if (arcNow()) {
      // offset start/end by the node radius along the connection
      const off = (p: { x: number; y: number }, q: { x: number; y: number }, k: number) => { const dx = q.x - p.x, dy = q.y - p.y, l = Math.hypot(dx, dy) || 1; return { x: p.x + (dx / l) * k, y: p.y + (dy / l) * k }; };
      const sa = off(a, b, e.from === r ? Math.max(30, arcRing * 0.55) : 9 + (nodeById(s, e.from)?.isBot ? 8 : 2));
      const eb = off(b, a, nodeById(s, e.to)?.isBot ? 16 : 10);
      d = e.from === r ? `M${sa.x},${sa.y} L${eb.x},${eb.y}` : lineStyle === 'step' ? curve(a, b) : curve({ ...sa, ang: a.ang }, { ...eb, ang: b.ang });
    } else d = curve({ x: a.x + (e.from === r ? 14 : 9) + (nodeById(s, e.from)?.isBot ? 21 : 15), y: a.y }, { x: b.x - (nodeById(s, e.to)?.isBot ? 16 : 10), y: b.y });
    el('path', { class: 'line', d, stroke: pathSet && !(pathSet.has(e.from)&&pathSet.has(e.to)) ? '#999' : branchColor(s, e.to), 'stroke-width': pathSet && pathSet.has(e.from)&&pathSet.has(e.to) ? 5 : Math.max(2, 6 - b.depth) }, g);
    el('path', { class: 'hit', d }, g);
    // marker when the branch carries instructions
    const n = s.branchPrompts.filter((p) => p.edgeId === e.id).length;
    if (n) {
      const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2;
      el('circle', { class: 'mark', cx: mx, cy: my, r: standingPrompts(s, e.id).length ? 5 : 3.5, fill: branchColor(s, e.to) }, g);
    }
  }

  for (const [id, p] of pos) {
    const node = nodeById(s, id)!;
    const isRoot = id === r;
    // Owner in the centre (circle/semicircle view): button as large as the free inner circle where the rays begin
    const bigRoot = isRoot && arcNow() && !!arcRing;
    const rad = bigRoot ? rootRad() : pathSet&&id===focusId ? 18 : isRoot ? 14 : 9;
    const g = el('g', { class: `node${voiceHl.has(id) ? ' vhl' : voiceDim && voiceHl.size && !isRoot ? ' dim' : ''}${bigRoot ? ' big' : ''}${sel?.kind === 'node' && sel.id === id ? ' on' : ''}${pathSet && !pathSet.has(id) ? ' dim' : ''}${pathSet && id === focusId ? ' focus' : ''}${node.blocker && !isRoot ? ' blocked' : ''}`, 'data-node': id, transform: `translate(${p.x},${p.y})` }, ng);
    if (node.isBot && !bigRoot) el('circle', { class: 'ring', r: rad + 6 }, g);
    if ((node.isBot && liveRuns.some((x) => x.nodeId === id && x.status === 'läuft')) || (isRoot && voiceBusy)) { const sp = el('g', { class: 'zs' }, g); el('circle', { class: 'spin-ring', r: bigRoot ? rad - 14 : rad + 11 }, sp); el('title', {}, sp).textContent = tr('arbeitet gerade', 'working right now'); }
    el('circle', { class: 'dot', r: rad }, g);
    if (node.isBot && bigRoot) el('circle', { class: 'ring', r: rad - 7 }, g);
    const leafHere = !children(s, id).length || collapsed.has(id);
    let t: SVGTextElement;
    if (arcNow() && !isRoot && leafHere && p.ang !== undefined) {
      // leaf nodes in the semicircle: label radiating outwards, mirrored on the left (readable)
      let deg = (p.ang * 180) / Math.PI;
      const left = Math.cos(p.ang) < 0;
      if (left) deg += 180;
      const off = rad + (node.isBot ? 11 : 6) + (collapsed.has(id) ? 16 : 0);
      t = el('text', { class: 'radial', x: left ? -off : off, y: 4, 'text-anchor': left ? 'end' : 'start', transform: `rotate(${deg})` }, g) as SVGTextElement;
    } else {
      t = el('text', { class: isRoot ? 'root' : '', x: 0, y: bigRoot ? 6 : isRoot && arcNow() ? rad + (node.isBot ? 26 : 22) : -(rad + (node.isBot ? 11 : 7)), 'text-anchor': 'middle' }, g) as SVGTextElement;
    }
    t.textContent = node.title;
    if (node.blocker) { const bz = el('g', { class: 'zs blk' }, g); el('circle', { cx: rad * 0.75, cy: -rad * 0.75, r: 4.5 }, bz); el('title', {}, bz).textContent = `${tr('Braucht dich', 'Needs you')}: ${node.blocker.text}`; }
    if (isRoot) { const nb = s.nodes.filter((x) => x.blocker).length; if (nb) { const bo = bigRoot ? rad * 0.7 : 0; const bw = el('g', { transform: `translate(${bo},${-bo})` }, g); const bz = el('g', { class: 'zs blk' }, bw); const bc = bigRoot ? 0 : rad; el('circle', { cx: bc, cy: -bc, r: 8 }, bz); const bt = el('text', { x: bc, y: -bc + 3.5, 'text-anchor': 'middle' }, bz); bt.textContent = String(nb); el('title', {}, bz).textContent = tr(`${nb} Stellen brauchen dich – Cockpit öffnen`, `${nb} places need you – open cockpit`); bz.setAttribute('data-act', 'cockpit'); } }
    const kidsN = children(s, id).length;
    if (kidsN) {
      const isCol = collapsed.has(id);
      const f = el('g', { class: `fold${isCol ? ' col' : ''}`, 'data-fold': id, transform: arcNow() && p.ang !== undefined && !isRoot ? `translate(${Math.cos(p.ang) * (rad + (node.isBot ? 15 : 9))},${Math.sin(p.ang) * (rad + (node.isBot ? 15 : 9))})` : bigRoot ? `translate(0,${rad - 20})` : `translate(${rad + (node.isBot ? 15 : 9)},0)` }, g);
      const fz = el('g', { class: 'zs' }, f);
      el('circle', { r: isCol ? 9 : 7.5 }, fz);
      const ft = el('text', { 'text-anchor': 'middle', y: isCol ? 3.6 : 3.6 }, fz);
      ft.textContent = isCol ? String(kidsN) : '−';
      el('title', {}, f).textContent = isCol ? tr(`${kidsN} Unterknoten zeigen`, `Show ${kidsN} sub-nodes`) : tr('Unterknoten einklappen', 'Collapse sub-nodes');
    }
  }
  drawActs(s);
  applyView(false);
  renderPop();
}

/** Action symbols above the selected bot (and above the owner): pass OK on, cascade, sweep, blockers, autorun. */
/** Radius of the big owner button: just inside the point where the rays begin. */
function rootRad() { return Math.max(30, arcRing * 0.55) - 5; }
function drawActs(s: GraphState) {
  if (sel?.kind !== 'node') return;
  const p = pos.get(sel.id);
  const n = nodeById(s, sel.id);
  if (!p || !n) return;
  const r = root(s);
  const isRoot = sel.id === r;
  const hasSubs = s.nodes.some((x) => x.isBot && x.id !== sel!.id && ancestors(s, x.id).includes(sel!.id));
  const items: [string, string, string][] = isRoot
    ? [['sweep', '▶ Sweep', tr('Alle Bots führen ihr „Bei OK“ aus (ganze Karte)', 'All bots run their "On OK" (whole map)')], ['next', 'OK ›', tr('OK an die oberste Bot-Ebene', 'OK to the top bot level')], ['blockers', `⚑ ${tr('Blocker', 'Blockers')}${s.nodes.some((x) => x.blocker) ? ` ${s.nodes.filter((x) => x.blocker).length}` : ''}`, tr('Wo wirst du gebraucht? Vorliegende Blocker im Cockpit anzeigen (kein KI-Lauf)', 'Where are you needed? Show existing blockers (no AI run)')], ['ping', '◎ Vox', tr('Vox: alle Bots aktualisieren sich von außen nach innen; nach deinen Entscheidungen läuft es von innen nach außen zurück', 'Ping: all bots update from the outside in; after your decisions it runs back from the inside out')], ['auto', autoSt?.on ? '■ Auto' : '∞ Auto', autoSt?.on ? tr('Autorun stoppen', 'Stop autorun') : tr('Autorun: gibt laufend OKs, bis du stoppst', 'Autorun: keeps giving OKs until you stop')], ['cockpit', '☰', 'Cockpit']]
    : [...(n.isBot && hasSubs ? [['next', 'OK ›', tr('OK an die nächste Ebene: Unter-Bots führen ihr „Bei OK“ aus', 'OK to the next level: sub-bots run their "On OK"')], ['zone', 'OK »', tr('OK-Kaskade: alle Bots in dieser Zone bis in die letzten Äste', 'OK cascade: all bots in this zone down to the last branches')]] as [string, string, string][] : []),
      ['addchild', tr('+ Unterknoten', '+ Sub-node'), tr('Neuen Unterknoten anlegen', 'Create a new sub-node')], ['remove', tr('Entfernen', 'Remove'), tr('Diesen Ast entfernen (mit Unterknoten, kommt in den Papierkorb)', 'Remove this branch (with sub-nodes, goes to the trash)')]];
  if (!items.length) return;
  const g = el('g', { transform: `translate(${p.x},${p.y})` }, $('nodes'));
  const z = el('g', { class: 'zs acts' }, g);
  const w = items.map(([, l]) => 14 + l.length * 6.6);
  const gap = 5, tot = w.reduce((a, b) => a + b, 0) + gap * (items.length - 1);
  let x = -tot / 2;
  const y = isRoot && arcNow() && arcRing ? -rootRad() * 0.5 - 10 : isRoot ? -52 : -46;
  items.forEach(([a, l, tip], i) => {
    const b = el('g', { class: `act${a === 'auto' && autoSt?.on ? ' hot' : ''}`, 'data-act': a, transform: `translate(${x},${y})` }, z);
    el('rect', { width: w[i], height: 20, rx: 10 }, b);
    const tx = el('text', { x: w[i] / 2, y: 14, 'text-anchor': 'middle' }, b); tx.textContent = l;
    el('title', {}, b).textContent = tip;
    x += w[i] + gap;
  });
}

/** follow=true only when the owner pans/zooms: then the window moves with the node. */
const activeLabelOffsets=new Map<string,number>();
function arrangeActiveLabels(){
  if(!connectionsView()||sel?.kind!=='node'||sel.id===root(S())){activeLabelOffsets.clear();return;}
  const entries=[...document.querySelectorAll('#nodes .known-to-selection')].map(g=>{
    const id=g.getAttribute('data-node')!,p=pos.get(id),t=g.querySelector('.connection-name'),dot=g.querySelector('.dot');
    if(!p||!t||!dot||id===root(S()))return null;
    const q=cameraPoint(p.x,p.y),left=labelLeft(id,p.ang??0),pad=(Number(dot.getAttribute('r'))+5)*view.k;
    const width=(t.textContent?.length??0)*Math.max(6.1,13*view.k*.52)+8;
    const x=q.x*view.k+(left?-pad:pad);
    return {id,t,left,pad,x,y:q.y*view.k,lo:left?x-width:x,hi:left?x:x+width};
  }).filter((x):x is NonNullable<typeof x>=>!!x).sort((a,b)=>Number(b.id===sel?.id)-Number(a.id===sel?.id)||a.y-b.y||a.id.localeCompare(b.id));
  const placed:typeof entries=[];
  for(const e of entries){
    let y=e.y;
    const step=Math.max(15,13*view.k+5);
    if(e.id!==sel.id){
      for(let k=0;k<20;k++){
        const overlaps=placed.some(p=>e.lo<p.hi+5&&e.hi>p.lo-5&&Math.abs(y-p.y)<step);
        if(!overlaps)break;
        const n=Math.floor(k/2)+1;y=e.y+(k%2?-1:1)*n*step;
      }
    }
    const target=y-e.y,old=activeLabelOffsets.get(e.id)??target,offset=Math.abs(target-old)<.4?target:old+(target-old)*.28;
    activeLabelOffsets.set(e.id,offset);
    e.t.setAttribute('transform','rotate('+(-orbitCamera*180/Math.PI)+')');
    e.t.setAttribute('text-anchor',e.left?'end':'start');
    e.t.setAttribute('x',String((e.left?-e.pad:e.pad)/view.k));
    e.t.setAttribute('y',String(4+offset/view.k));
    placed.push({...e,y:e.y+offset});
  }
}
let lastViewFont='',lastPopFollow=0;
function applyView(follow = true) {
  vp.setAttribute('transform', `translate(${view.x},${view.y}) scale(${view.k}) rotate(${cameraAngle()*180/Math.PI})`);
  // labels stay readable when zooming out: at least ~11.5 px on screen
  const isNetwork=connectionsView();
  svg.classList.toggle('network-map',isNetwork);
  const legendR=proximityRadii[5]+proximityBands[5]/2+38;
  svg.classList.toggle('network-legend-visible',isNetwork&&legendR*view.k<Math.min(innerWidth,Math.max(160,innerHeight-80))*.52);
  const font=(isNetwork?13:Math.max(13,Math.round(11.5/view.k*4)/4)).toFixed(2);
  if(font!==lastViewFont){lastViewFont=font;svg.style.setProperty('--fs',font+'px');svg.style.setProperty('--zf',(Number(font)/13).toFixed(3));}
  if(isNetwork){const m=document.querySelector('#nodes .connection-person.owner .connection-name');m?.setAttribute('transform','rotate('+(-cameraAngle()*180/Math.PI)+')');}
  arrangeActiveLabels();
  if(isNetwork){
    if(hoverPointer&&!drag&&!rotDrag&&performance.now()-lastHoverScan>90){
      lastHoverScan=performance.now();
      const t=document.elementFromPoint(hoverPointer.x,hoverPointer.y);
      if(t&&svg.contains(t))setConnectionHover(networkHit(hoverPointer.x,hoverPointer.y,t));else setConnectionHover(null);
    }
    paintNetworkHover();
  }
  if(connectionsView()&&orbitFollow){
    const g=document.querySelector('#nodes [data-node="'+CSS.escape(orbitFollow)+'"]');
    const t=g?.querySelector('.connection-name'),dot=g?.querySelector('.dot');
    if(t&&dot){const left=orbitFollowLeft,r=Number(dot.getAttribute('r'))+5;t.setAttribute('transform','rotate('+(-orbitCamera*180/Math.PI)+')');t.setAttribute('x',String(left?-r:r));t.setAttribute('text-anchor',left?'end':'start');}
  }
  if (!$('pop').hidden&&(!follow||!connectionsView()||(!orbitPlaying&&performance.now()-lastPopFollow>100))){lastPopFollow=performance.now();placePop(follow);}
}

function viewFor(pts: { x: number; y: number }[], padX = 220, padY = 80) {
  const xs = pts.map((p) => p.x), ys = pts.map((p) => p.y);
  const w = Math.max(...xs) - Math.min(...xs) + padX, h = Math.max(...ys) - Math.min(...ys) + padY;
  const k = Math.min(1.4, Math.min(innerWidth / w, innerHeight / h));
  return { k, x: (innerWidth - (Math.max(...xs) + Math.min(...xs)) * k) / 2, y: (innerHeight - (Math.max(...ys) + Math.min(...ys)) * k) / 2 };
}

function fit() {
  // circle/semicircle: more margin for the radiating labels
  if (connectionsView()) {
    orbitFollow=null;orbitCamera=0;orbitUpdate();
    const usable=Math.max(160,innerHeight-80);
    Object.assign(view,{k:Math.min(1.25,Math.min(innerWidth,usable)*.72/(2*proximityRadii[3])),x:innerWidth/2,y:usable/2});
  } else if (mode === 'circle' && !focusId) {
    // circle: fit to the full radius so nothing leaves the view while rotating
    const R = Math.max(230, ...[...pos.values()].map((p) => p.r ?? 0)) + 170;
    Object.assign(view, viewFor([{ x: -R, y: -R }, { x: R, y: R }], 0, 0));
  } else Object.assign(view, arcNow() ? viewFor([...pos.values()], 520, 380) : viewFor([...pos.values()]));
  applyView();
}

/** Smooth transition: node positions and view glide to the target in ~550 ms. */
let animFrame = 0;
function animateTo(target: typeof pos, targetView: { k: number; x: number; y: number }) {
  cancelAnimationFrame(animFrame);
  const from = new Map([...pos].map(([k, v]) => [k, { ...v }]));
  const v0 = { ...view };
  const t0 = performance.now(), D = 550;
  const ease = (t: number) => (t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2);
  const step = (now: number) => {
    const t = Math.min(1, (now - t0) / D), e = ease(t);
    pos = new Map([...target].map(([k, b]) => {
      const a = from.get(k) ?? { ...b, x: b.x, y: b.y };
      return [k, { ...b, x: a.x + (b.x - a.x) * e, y: a.y + (b.y - a.y) * e }];
    }));
    view.k = v0.k + (targetView.k - v0.k) * e; view.x = v0.x + (targetView.x - v0.x) * e; view.y = v0.y + (targetView.y - v0.y) * e;
    render();
    if (t < 1) animFrame = requestAnimationFrame(step);
  };
  animFrame = requestAnimationFrame(step);
}

function setFocus(id: string | null, route?:{from:string;to:string;text:string;path?:string[]}) {
  requestRoute=route??null;
  cancelAnimationFrame(animFrame);
  if(id===root(S()))id=null;
  if(id&&!nodeById(S(),id))return;
  if(!focusId&&id)returnView={...view};
  focusId=id;
  satellitePlans=[];satelliteTrail=[];satellitePoints.clear();satelliteMoving=false;
  if(!id){sel=null;draw();if(returnView){Object.assign(view,returnView);applyView();}else fit();returnView=null;return;}
  sel=null;
  const prev=new Map([...pos].map(([k,v])=>[k,{...v}]));
  layout(S());const target=pos;
  const active=requestRoute?requestOptions(S(),requestRoute.from,requestRoute.to).flat():focusPath;
  const pts=(active.length?active:focusPath).map(x=>target.get(x)!).filter(Boolean);
  const tv=viewFor(pts,320,360);
  pos=prev;updatePlaneBtn();animateTo(target,tv);
}
// ───────── Popover ─────────

function anchor(): { x: number; y: number } | null {
  if (!sel) return null;
  const s = S();
  let p: { x: number; y: number } | undefined;
  if (sel.kind === 'node') { const q = pos.get(sel.id); p = q && { x: q.x, y: q.y + 18 }; }
  else {
    const e = s.edges.find((x) => x.id === sel!.id);
    const a = e && pos.get(e.from), b = e && pos.get(e.to);
    if (a && b) p = { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2 + 10 };
  }
  if (!p) return null;
  const q=cameraPoint(p.x,p.y);
  return { x: q.x * view.k + view.x, y: q.y * view.k + view.y };
}

/**
 * Place the window. An already open window stays put when only the content or the
 * layout changes (running bots) – otherwise it would jump away from under the pointer.
 */
function placePop(force = false) {
  const pop = $('pop');
  if (pop.dataset.dragged === pop.dataset.key && pop.style.top) return; // moved by the user: leave it
  if (pop.classList.contains('big')) { pop.style.left = ''; pop.style.top = ''; pop.style.maxHeight = ''; return; }
  const key = pop.dataset.key ?? '';
  const cap = pop.classList.contains('sized') ? 4000 : 620;
  if(pop.classList.contains('person-popup')){
    const a=anchor();if(!a)return;
    const node=sel?.kind==='node'?document.querySelector('#nodes [data-node="'+CSS.escape(sel.id)+'"]'):null;
    const dot=node?.querySelector('.dot')?.getBoundingClientRect();
    const rect=node?.querySelector('.connection-name')?.getBoundingClientRect();
    const tracking=!!orbitFollow&&sel?.kind==='node'&&sel.id===orbitFollow;
    const cx=tracking?innerWidth*.5:dot?(dot.left+dot.right)/2:a.x,cy=tracking?orbitFocusY():dot?(dot.top+dot.bottom)/2:a.y;
    const margin=16,gap=18,bottomSafe=innerWidth<=700?126:82;
    const below=tracking?cy+Math.max(14,(dot?.height??18)/2)+gap:Math.max(cy,dot?.bottom??cy,rect?.bottom??cy)+gap;
    const above=Math.min(cy,dot?.top??cy,rect?.top??cy)-gap;
    const maxH=personWindowMaxHeight();
    const belowSpace=innerHeight-bottomSafe-below,aboveSpace=above-margin;
    const useBelow=!!orbitFollow||belowSpace>=Math.min(260,maxH)||belowSpace>=aboveSpace;
    const available=useBelow?belowSpace:aboveSpace;
    pop.style.maxHeight=Math.max(160,Math.min(maxH,available))+'px';
    const w=pop.offsetWidth,h=pop.offsetHeight;
    const x=cx-w*.67,y=useBelow?below:above-h;
    pop.style.left=Math.max(margin,Math.min(innerWidth-w-margin,x))+'px';
    pop.style.top=Math.max(margin,Math.min(innerHeight-h-bottomSafe,y))+'px';
    pop.dataset.placed=key;return;
  }
  if (!force && pop.dataset.placed === key && pop.style.top) {
    const top = parseFloat(pop.style.top);
    pop.style.maxHeight = `${Math.max(140, Math.min(cap, innerHeight - top - 8))}px`;
    return;
  }
  const a = anchor();
  if (!a) { pop.hidden = true; return; }
  pop.style.maxHeight = '';
  const w = pop.offsetWidth, h = pop.offsetHeight;
  // stay below the node (node and action symbols visible); rather shorter than above
  let top = a.y + 6;
  let left = a.x - w / 2;
  if (innerHeight - top < Math.min(h, 420) + 8) {
    // not enough room below: beside the node (node stays visible), vertically as tall as needed
    top = Math.max(8, Math.min(innerHeight - Math.min(h, 620) - 8, a.y - Math.min(h, 620) / 2));
    // gap larger than half the width of the action buttons above the node
    const gap = 140;
    left = a.x + gap + w < innerWidth - 8 ? a.x + gap : a.x - w - gap;
  }
  top = Math.max(8, top);
  pop.style.left = `${Math.max(8, Math.min(innerWidth - w - 8, left))}px`;
  pop.style.top = `${top}px`;
  pop.style.maxHeight = `${Math.max(140, Math.min(cap, innerHeight - top - 8))}px`;
  pop.dataset.placed = key;
}

function promptChip(p: BranchPrompt) {
  const s = S();
  const t = p.taskId ? s.agentTasks.find((x) => x.id === p.taskId) : null;
  const status = p.kind === 'dauerhaft' ? '' : t ? ` · ${ST(t.status)}` : tr(' · notiert', ' · noted');
  return `<span class="chip ${p.kind === 'dauerhaft' ? 'standing' : ''}" title="${esc(p.createdAt.slice(0, 16).replace('T', ' '))}${p.via === 'stimme' ? tr(' · per Stimme', ' · by voice') : ''}">${esc(p.text.length > 48 ? p.text.slice(0, 46) + '…' : p.text)}${esc(status)}${p.kind === 'dauerhaft' ? ` <b data-run="${p.id}" title="${tr('jetzt ausführen', 'run now')}">▶</b>` : ''} <b data-del="${p.id}" title="${tr('entfernen', 'remove')}">×</b></span>`;
}

type RT = BotMember['runtime'];
interface Opt { group: string; runtime: RT; model: string; label: string; open?: { app?: string; url?: string } }
// A: Who works? "Works on its own on your Mac" (immediately, no chat needed) or "In chat" (waits until you pick up the task in the chat).
// B: Provider/place is in the name. C: Pace (fast/thorough) is chosen separately below.
// A function (not a constant): the language is only known once the state is loaded.
const OPTIONS = (): Opt[] => {
  const G1 = tr('Arbeitet selbst · auf deinem Mac · sofort', 'Works on its own · on your Mac · immediately');
  const G2 = tr('Im Chat · wartet, bis du ihn im Chat abholst', 'In chat · waits until you pick it up in the chat');
  return [
    { group: G1, runtime: 'claude', model: 'auto', label: tr('Auto · Mind wählt das Modell', 'Auto · Mind chooses the model') },
    { group: G1, runtime: 'claude', model: 'fable', label: tr('Claude Fable 5.2 (am stärksten, braucht am meisten Kontingent)', 'Claude Fable 5.2 (strongest, uses the most quota)') },
    { group: G1, runtime: 'claude', model: 'sonnet', label: 'Claude Sonnet' },
    { group: G1, runtime: 'claude', model: 'opus', label: tr('Claude Opus (stärker, langsamer)', 'Claude Opus (stronger, slower)') },
    { group: G1, runtime: 'claude', model: 'haiku', label: tr('Claude Haiku (am schnellsten)', 'Claude Haiku (fastest)') },
    { group: G1, runtime: 'codex', model: '', label: 'ChatGPT (Codex)' },
    { group: tr('Lokal · kostenlos · auf deinem Mac', 'Local · free · on your Mac'), runtime: 'local', model: 'qwen', label: tr('Qwen (Ollama) – liest Web und Dateien, ändert nichts', 'Qwen (Ollama) – reads web and files, changes nothing') },
    { group: tr('Lokal · kostenlos · auf deinem Mac', 'Local · free · on your Mac'), runtime: 'local', model: 'strata', label: tr('Strata – aktives lokales Modell (Lesewerkzeuge)', 'Strata – active local model (read-only tools)') },
    { group: G2, runtime: 'chat', model: 'claude-desktop', label: tr('Claude-App', 'Claude app'), open: { app: 'Claude' } },
    { group: G2, runtime: 'chat', model: 'chatgpt-desktop', label: tr('ChatGPT-App', 'ChatGPT app'), open: { app: 'ChatGPT' } },
    { group: G2, runtime: 'chat', model: 'claude.ai', label: tr('claude.ai im Browser', 'claude.ai in the browser'), open: { url: 'https://claude.ai/new' } },
    { group: G2, runtime: 'chat', model: 'chatgpt.com', label: tr('chatgpt.com im Browser', 'chatgpt.com in the browser'), open: { url: 'https://chatgpt.com/' } },
    { group: tr('Ohne KI', 'Without AI'), runtime: 'test', model: '', label: tr('Test-Bot', 'Test bot') },
    ...ANTHROPIC_MODELS.map(m=>({group:tr('Claude Code · Anthropic API-Guthaben','Claude Code · Anthropic API credits'), runtime:'claude-api' as const, model:m.id, label:`Claude ${m.label} (API)`})),
  ];
};
let modelMenu: false | 'set' | 'add' = false;
let nodeMenu: null | 'menu' | 'archive' | 'link' | 'instr' | 'uprompt' | 'reich' | 'share' = null;
let replyKey: string | null = null;
let chatPend: { key: string; nodeId: string; threadId: string; readonly: boolean }[] = [];
const optOf = (m: { runtime: string; model: string }) => OPTIONS().find((o) => o.runtime === m.runtime && (o.model === m.model || (m.runtime === 'chat' && !m.model && o.model === 'claude-desktop')));
const mlabel = (m: { runtime: string; model: string }) => optOf(m)?.label ?? `${m.runtime}${m.model ? ' · ' + m.model : ''}`;
const CHAT_SHORT: Record<string, string> = { 'chatgpt.com': 'ChatGPT', 'claude.ai': 'Claude', 'chatgpt-desktop': 'ChatGPT-App', 'claude-desktop': 'Claude-App' }; // brand names, same in both languages
const short = (m: { runtime: string; model: string; chatModel?: string }) =>
  m.runtime === 'claude' && m.model === 'auto' ? 'Auto (Mind)' : m.runtime === 'claude' ? (m.model === 'fable' ? 'Claude Fable 5.2' : `Claude ${m.model[0]?.toUpperCase() ?? ''}${m.model.slice(1)}`) : m.runtime === 'codex' ? 'ChatGPT (Codex)' : m.runtime === 'chat' ? `${CHAT_SHORT[m.model] || 'Chat'}${m.chatModel ? ' ' + m.chatModel : ''}` : mlabel(m);

function membersOf(id: string): { runtime: RT; model: string; chatModel?: string }[] {
  const p = nodeById(S(), id)?.agentProfile;
  if (p?.members?.length) return p.members;
  const rt = runtimeOf(id);
  if (rt === 'chat') return [{ runtime: 'chat', model: 'claude-desktop' }];
  if (rt === 'standard') return [{ runtime: 'claude', model: 'sonnet' }];
  return [{ runtime: rt as RT, model: rt === 'claude' ? (p?.model && p.model !== 'unbestimmt' ? p.model.split(' ')[0] : 'haiku') : '' }];
}

function setMembers(id: string, members: { runtime: RT; model: string; chatModel?: string }[]) {
  const n = nodeById(S(), id)!;
  n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' }), members, session: null };
}

const CHEV = '<svg class="chev" width="10" height="6" viewBox="0 0 10 6"><path d="M1 1l4 4 4-4" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round"/></svg>';
const SUMMARIZE = () => tr('Kurzlage neu: dg set-todos mit 3× "+Befund → To-do" und 2× "-Befund → To-do", stichpunktartig, To-do mit Verb zuerst, je max. 8 Wörter. Ändere sonst nichts.', 'New short status: dg set-todos with 3× "+finding → to-do" and 2× "-finding → to-do", in bullet points, to-do starting with a verb, max. 8 words each. Change nothing else.');
let detailsOpen = false;
let big = false;
let minimized = false;

const CHAT_MODELS_GPT = ['Auto', 'gpt-6-astra', 'Thinking', 'Pro'];
const CHAT_MODELS_CLAUDE = ['Fable 5.2', 'Opus', 'Sonnet', 'Haiku'];
const EFFORTS = (): [string, string][] => [['low', tr('schnell', 'fast')], ['medium', tr('normal', 'normal')], ['high', tr('gründlich', 'thorough')], ['xhigh', tr('sehr gründlich', 'very thorough')], ['max', tr('maximal', 'maximum')]];
const effortOf = (id: string) => nodeById(S(), id)?.agentProfile?.effort ?? 'low';
/** Work folders a node inherits from above (not its own). */
const inheritedDirs = (id: string) => ancestors(S(), id).flatMap((a) => (nodeById(S(), a)?.workDirs ?? []).map((d) => ({ d, from: nodeById(S(), a)!.title })));

/** Header row of a bot: "haiku + sonnet ⌄ +  ↗ … ⋯". */
function modelHead(id: string) {
  const ms = membersOf(id);
  const hasChat = ms.some((m) => m.runtime === 'chat');
  const win = `<span class="ic" data-a="big" title="${big ? tr('Verkleinern', 'Make smaller') : tr('Groß ansehen', 'View large')}">${big ? '⤡' : '⤢'}</span><span class="ic" data-a="nmenu" title="${tr('Mehr', 'More')}">⋯</span><span class="ic" data-a="min" title="${minimized ? tr('Wieder öffnen', 'Reopen') : tr('Minimieren', 'Minimize')}">${minimized ? '▢' : '–'}</span><span class="ic" data-a="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span>`;
  // Row 1: name + window buttons · row 2: models (full width) + bot actions
  return `<div class="mhead mh2"><div class="mrow1"><span class="mtitle" data-rename="${esc(id)}" title="${tr('Doppelklick: umbenennen', 'Double-click: rename')}">${esc(nodeById(S(), id)?.title)}</span><span class="sp"></span>${win}</div><div class="mrow2"><span class="dd-btn" data-a="mset" title="${esc(ms.map(mlabel).join(' + '))} – ${tr('Modell, Denkstufe, Zugriff', 'model, reasoning level, access')}">${ms.map(short).map(esc).join(' + ')}${ms.length ? `<i class="eff">· ${esc(EFFORTS().find((e) => e[0] === effortOf(id))?.[1] ?? '')}${nodeById(S(), id)?.private ? tr(' · privat', ' · private') : ''}</i>` : ''} ${CHEV}</span><span class="ic plus" data-a="mmore" title="${tr('weiteres Modell (Abstimmung)', 'another model (vote)')}">+</span>${hasChat ? `<span class="where chat" title="${tr('Dieser Bot arbeitet im Chat: Aufträge warten, bis du sie dort abholst', 'This bot works in the chat: tasks wait until you pick them up there')}">Chat</span><span class="ic" data-a="open-chat" title="${tr('Chat öffnen', 'Open chat')}">↗</span>` : ms.some((m) => m.runtime === 'claude' || m.runtime === 'codex') ? `<span class="where mac" title="${tr('Dieser Bot arbeitet selbst auf deinem Mac (dein Abo). Hier im Fenster mit ihm sprechen – Mikrofon in der Mind-App.', 'This bot works on its own on your Mac (your subscription). Talk to it here in the window – microphone in the Mind app.')}">Mac</span><span class="ic" data-a="open-chat" title="${nodeById(S(), id)?.agentProfile?.chatUrl ? tr('Gespeicherten Chat dieses Bots öffnen', "Open this bot's saved chat") : tr(`Mit diesem Bot im ${ms.every((m) => m.runtime === 'codex') ? 'ChatGPT' : 'Claude'}-Chat weiterarbeiten (Start-Auftrag wird mitgegeben)`, `Continue with this bot in ${ms.every((m) => m.runtime === 'codex') ? 'ChatGPT' : 'Claude'} chat (start task included)`)}">↗</span>` : ''}<span class="sp"></span>${id === root(S()) ? `<span class="ic act" data-a="cleanup" title="${tr('Aufräumen: Zusammenfassungen und Kurzlagen verdichten, Erledigtes schließen, Doppeltes zusammenführen – mit Vorschau', 'Tidy up: condense summaries and short status, close finished items, merge duplicates – with preview')}">🧹</span>` : ''}<span class="ic act" data-a="update" title="${tr('Aktualisieren: Lage prüfen, Daten und Arbeitsanweisung pflegen, Unter-Bots anstoßen', 'Update: check the situation, maintain data and work instruction, nudge sub-bots')}">↻</span><span class="ic ${nodeMenu === 'instr' ? 'on' : ''}" data-a="instr" title="${tr('Arbeitsanweisung dieses Bereichs', 'Work instruction of this area')}">≡</span></div></div>`;
}

function botSourceMenu(id: string) {
  const n = nodeById(S(), id)!;
  const p = n.agentProfile;
  if (n.remote) return '';
  const chosen = sourceConnectors(p);
  const labels = { web: 'Web', gmail: 'Gmail', drive: 'Drive / Docs / Sheets', calendar: tr('Kalender', 'Calendar') };
  const ids = [...new Set([...(n.sourceIds ?? []), ...(p?.allowedSourceIds ?? [])])].filter(sid => S().sources.some(x => x.id === sid));
  const all = p?.sourceMode !== 'selected' && !p?.allowedSourceIds.length;
  return `<div class="grp">${tr('Quellen / Connectors', 'Sources / connectors')}</div>
    <div class="seg">${SOURCE_CONNECTORS.map(k => `<span class="${chosen.includes(k) ? 'on' : ''}" data-source-connector="${k}">${chosen.includes(k) ? '✓ ' : ''}${labels[k]}</span>`).join('')}</div>
    <div class="grp"><i>${tr('Connector-Regeln greifen bei lokalen Claude-Bots; bei Codex und externem Chat nur als Arbeitsanweisung.', 'Connector rules apply to local Claude bots; for Codex and external chat they are instructions only.')}</i></div>
    ${ids.length ? `<div class="grp">${tr('Quellen am Knoten', 'Node sources')}</div><div class="seg"><span class="${all ? 'on' : ''}" data-source-all="1">${tr('Alle', 'All')}</span><span class="${!all && !p?.allowedSourceIds.length ? 'on' : ''}" data-source-all="0">${tr('Keine', 'None')}</span></div>${ids.map(sid => { const on = all || p?.allowedSourceIds.includes(sid); return `<div class="opt ${on ? 'cur' : ''}" data-source-id="${esc(sid)}">${on ? '☑' : '☐'} ${esc(S().sources.find(x => x.id === sid)?.title)}</div>`; }).join('')}` : ''}
  `;
}

function modelMenuHtml(id: string) {
  if (!modelMenu) return '';
  const ms = membersOf(id);
  const groups = [...new Set(OPTIONS().map((o) => o.group))];
  const adding = modelMenu === 'add';
  const chatM = ms.findIndex((m) => m.runtime === 'chat');
  const cli = ms.some((m) => m.runtime === 'claude' || m.runtime === 'codex');
  const isClaudeChat = chatM >= 0 && /claude/.test(ms[chatM].model);
  const sugg = isClaudeChat ? CHAT_MODELS_CLAUDE : CHAT_MODELS_GPT;
  const chatField = !adding && chatM >= 0 ? `<div class="grp">${tr('Modell im Chat', 'Model in chat')}</div><div class="seg">${sugg.map((x) => `<span class="${(ms[chatM].chatModel ?? '') === x ? 'on' : ''}" data-chatpick="${esc(x)}">${esc(x)}</span>`).join('')}</div>
    <div class="seg"><input id="chat-model" data-chatm="${chatM}" placeholder="${tr('anderes Modell eintippen ↵', 'type another model ↵')}" value="${esc(sugg.includes(ms[chatM].chatModel ?? '') ? '' : ms[chatM].chatModel ?? '')}"></div>` : '';
  const effortSeg = `<div class="grp">${tr('Tempo / Denkstufe', 'Pace / reasoning level')}${!cli && chatM >= 0 ? ` <i>${tr('– wird dem Chat als Arbeitsweise mitgegeben', '– passed to the chat as a way of working')}</i>` : ''}</div><div class="seg">${EFFORTS().map(([k, l]) => `<span class="${effortOf(id) === k ? 'on' : ''}" data-effort="${k}">${l}</span>`).join('')}</div>`;
  const mailMode = nodeById(S(), id)?.agentProfile?.mailSend ?? 'ok';
  const mailSeg = cli ? `<div class="grp">${tr('E-Mail senden', 'Send email')} <i>${tr('– Web, Drive, Gmail lesen und Entwürfe gehen immer', '– web, Drive, Gmail reading and drafts always work')}</i></div><div class="seg"><span class="${mailMode === 'ok' ? 'on' : ''}" data-mail="ok" title="${tr('Senden, Antworten, Einladungen, Drive-Teilen nur, wenn du oder der Chef OK gibt', 'Sending, replying, invitations, Drive sharing only when you or the boss give OK')}">${tr('nur nach OK', 'only after OK')}</span><span class="${mailMode === 'immer' ? 'on' : ''}" data-mail="immer" title="${tr('Bot darf selbst senden', 'Bot may send on its own')}">${tr('dauerhaft erlaubt', 'always allowed')}</span></div>` : '';
  const botVoice = tts?.botVoices?.[id] ?? '';
  const voiceSeg = !tts ? '' : tts.provider !== 'elevenlabs'
    ? `<div class="grp">${tr('Stimme', 'Voice')} <i>${tr('– eigene Stimmen je Bot gibt es mit ElevenLabs (Regeln → Vorlesen)', '– per-bot voices need ElevenLabs (Rules → Read aloud)')}</i></div>`
    : `<div class="grp">${tr('Stimme', 'Voice')} <i>${tr('– ElevenLabs, nur für diesen Bot', '– ElevenLabs, this bot only')}</i></div><div class="seg botvoice"><select data-botvoice="${esc(id)}"><option value="">${tr('Standardstimme', 'Default voice')}</option>${tts.elevenVoices.map(([vid, n]) => `<option value="${esc(vid)}" ${botVoice === vid ? 'selected' : ''}>${esc(n)}</option>`).join('')}</select><span data-voicetest="${esc(id)}" title="${tr('Stimme anhören', 'Listen to the voice')}">▶ ${tr('Probe', 'Test')}</span></div>`;
  const seg = !adding ? chatField + effortSeg + voiceSeg + (cli ? `<div class="grp">${tr('Zugriff', 'Access')}</div><div class="seg"><span data-a="reich" title="${tr('Reich: eigener Knoten, Unterknoten und Arbeitsordner – dort darf der Bot alles', 'Realm: own node, sub-nodes and work folders – the bot may do anything there')}">${tr('Reich · Arbeitsordner · privat …', 'Realm · work folders · private …')}</span></div>` : '') + mailSeg : '';
  // Order: 1. settings (pace, access, email – short, always visible), 2. models
  return `<div class="menu dd">
    ${!adding ? `<div class="opt ${ms.length === 1 && ms[0].model === 'auto' ? 'cur' : ''}" data-mopt="0">${tr('Auto · Mind wählt je Aufgabe', 'Auto · Mind chooses per task')}</div>` + botSourceMenu(id) : ''}
    ${seg}
    ${!adding && ms.length > 1 ? `<div class="grp">${tr('Abstimmung · ★ = Vorsitz', 'Vote · ★ = chair')}</div>${ms.map((m, i) => `<div class="opt" data-chair="${i}">${i === 0 ? '★' : '☆'} ${esc(mlabel(m))}<b data-mdel="${i}">×</b></div>`).join('')}` : ''}
    ${adding ? `<div class="grp">${tr('Weiteres Modell – Frage geht an alle, dann Abstimmung', 'Another model – the question goes to all, then a vote')}</div>` : ''}
    ${groups.map((g) => `<div class="grp">${esc(g)}</div>${OPTIONS().map((o, i) => (o.group === g && (adding || o.model !== 'auto') ? `<div class="opt ${!adding && ms.length === 1 && optOf(ms[0]) === o ? 'cur' : ''}" ${adding ? `data-madd="${i}"` : `data-mopt="${i}"`}>${!adding && ms.length === 1 && optOf(ms[0]) === o ? '● ' : ''}${esc(o.label)}</div>` : '')).join('')}`).join('')}
  </div>`;
}

/** "Finding → to-do": to-do in bold, finding small underneath. Old entries without an arrow stay single-line. */
function tdItem(x: string, k: 'pos' | 'neg') {
  const m = x.split(/\s*(?:→|->|=>)\s*/);
  if (m.length < 2) return `<div class="td ${k}">${md(x)}</div>`;
  const todo = m.slice(1).join(' → ');
  return `<div class="td ${k}"><b>${md(todo)}</b><span class="bef">${md(m[0])}</span></div>`;
}

/** Top of a strategy node: best variant of its own strategy (by the inherited ranking rule), below it places 2–3 in grey. */
function bestHtml(id: string) {
  const s = S(); const n = nodeById(s, id)!;
  const ruled = [id, ...ancestors(s, id)].some((x) => nodeById(s, x)?.bestRule?.text);
  if (!n.best && !ruled) return '';
  const num = (v: number | undefined, d = 0) => v === undefined ? '?' : v.toLocaleString(LOC(), { maximumFractionDigits: d });
  const fw = (e: BestEntry) => e.forward === 'ja' ? `<span class="fw ok" title="${tr('Hält auch im Walk-Forward', 'Holds in walk-forward too')}">${tr('vorwärts', 'forward')} ✓</span>` : e.forward === 'nein' ? `<span class="fw no" title="${tr('Kippt im Walk-Forward – Warnung, kein Ausschluss', 'Fails in walk-forward – warning, not exclusion')}">${tr('vorwärts', 'forward')} ✗</span>` : `<span class="fw" title="${tr('Walk-Forward noch nicht geprüft', 'Walk-forward not checked yet')}">${tr('vorwärts', 'forward')} ?</span>`;
  const row = (e: BestEntry, cls: string, rank: number) => `<div class="bv ${cls}"${e.basis ? ` title="${esc(tr('Basis', 'Basis') + ': ' + e.basis)}"` : ''}><span class="rk">${rank}</span><b>${esc(e.name)}</b><span class="m">${e.profitEur === undefined ? '?' : (e.profitEur >= 0 ? '+' : '') + num(e.profitEur)} ${esc(e.unit ?? '€')}</span><span class="m">Sharpe ${num(e.sharpe, 2)}</span><span class="m">DD ${num(e.maxDdPct, 1)} %</span>${fw(e)}</div>`;
  if (!n.best) return `<div class="best empty">${tr('Beste Variante: noch nicht ermittelt.', 'Best variant: not determined yet.')}</div>`;
  return `<div class="best">${row(n.best.top, 'top', 1)}${n.best.runners.map((r, i) => row(r, 'run', i + 2)).join('')}<div class="tdmeta">${esc(n.best.at.slice(0, 10))} · ${esc(who(n.best.by))}${n.best.top.basis ? ` · ${esc(n.best.top.basis)}` : ''}</div></div>`;
}

function todosHtml(id: string, bot: boolean) {
  const n = nodeById(S(), id)!;
  const t = n.todos;
  const refresh = bot ? `<span class="ic sm" data-a="summarize" title="${tr('Kurzlage vom Bot neu erstellen lassen', 'Have the bot recreate the short status')}">↻</span>` : '';
  if (!t) return `<div class="todos empty">${tr('Noch keine Kurzlage.', 'No short status yet.')}${bot ? ' ' + refresh : nodeById(S(), id)?.remote ? '' : ` <span class="hint">${tr('+ oben im Fenster legt einen Agenten an.', '+ at the top of the window creates an agent.')}</span>`}</div>`;
  return `<div class="todos">
    ${t.pos.map((x) => tdItem(x, 'pos')).join('')}
    ${t.neg.map((x) => tdItem(x, 'neg')).join('')}
    <div class="tdmeta">${esc(t.at.slice(0, 10))} · ${esc(who(t.by))} ${refresh}</div>
  </div>`;
}

const openSteps = new Set<string>();
const SPIN_WORDS = () => [tr('Grübelt', 'Pondering'), tr('Prüft', 'Checking'), tr('Sortiert', 'Sorting'), tr('Kombobuliert', 'Cogitating'), tr('Wägt ab', 'Weighing up'), tr('Sichtet', 'Reviewing'), tr('Tüftelt', 'Tinkering'), tr('Rechnet nach', 'Recalculating'), tr('Sinniert', 'Musing')];
let spinIdx = 0;
let lastCount = 0;

/** Below the short status: state (brief), latest conversation visible, older items and open points expandable. */
function miniLine(id: string) {
  const t = nodeById(S(), id)?.todos;
  return `${CHEV.replace('M1 1l4 4 4-4', 'M1 5l4-4 4 4')} ${tr('Kurzlage', 'Short status')}${t ? ` · <b class="p">${t.pos.length} +</b> <b class="n">${t.neg.length} –</b> · ${esc((t.pos[0] ?? '').replace(/\s–.*$/, '').slice(0, 48))}` : ''}`;
}

function chefOf(id: string): string | null {
  for (const a of ancestors(S(), id).reverse()) if (nodeById(S(), a)?.isBot) return a;
  return null;
}

function detailsHtml(n: { id: string; summary: string; openPoints: string[]; isBot?: boolean }) {
  const chef = n.isBot ? null : chefOf(n.id);
  const f = n.isBot ? (m: BotMessage) => m.to === n.id || m.from === n.id : (m: BotMessage) => m.about === n.id;
  const all = S().botMessages.filter(f);
  const lim = big ? 30 : 3;
  const recent = n.isBot || chef ? talkHtml(f, n.isBot ? n.id : chef, lim) : '';
  const olderN = Math.max(0, all.length - lim);
  const older = olderN;
  const instr = nodeById(S(), n.id)?.instruction;
  const area = new Set([n.id, ...descendants(S(), n.id)]);
  const decs = S().decisions.filter((d) => area.has(d.nodeId)).slice().sort((a, b) => (b.at ?? b.date ?? '').localeCompare(a.at ?? a.date ?? ''));
  const supersededBy = new Map(S().decisions.filter((d) => d.refersTo).map((d) => [d.refersTo!, d.id] as const));
  const decHtml = decs.length ? `<div class="decs"><div class="grp">${tr('Entscheidungen', 'Decisions')}</div>${decs.slice(0, big ? 50 : 8).map((d) => `<div class="dec ${d.kind}${supersededBy.has(d.id) ? ' old' : ''}"><i>${esc(d.date ?? '?')} · ${esc(d.kind)}${d.nodeId !== n.id ? ` · ${esc(nodeById(S(), d.nodeId)?.title ?? d.nodeId)}` : ''}${d.by ? ` · ${esc(who(d.by))}` : ''}</i><b>${md(d.content)}</b>${d.rationale ? `<span>${md(d.rationale)}</span>` : ''}${supersededBy.has(d.id) ? `<span class="sup">${tr('überholt durch spätere Korrektur', 'superseded by a later correction')}</span>` : ''}</div>`).join('')}</div>` : '';
  if (!nodeFilesCache.has(n.id)) loadNodeFiles(n.id);
  const files = (nodeFilesCache.get(n.id) ?? []).filter((f) => !/^(CLAUDE|AGENTS)\.md$/.test(f.path));
  const filesHtml = files.length ? `<div class="files"><div class="grp">${tr('Dateien', 'Files')}</div>${files.slice(0, 30).map((f) => `<div class="file" data-a="readfile" data-id="${esc(f.path)}" title="${/\.(pdf|png|jpe?g|gif|webp|svg|html?)$/i.test(f.path) ? tr('Klicken zum Ansehen', 'Click to view') : tr('Klicken zum Lesen', 'Click to read')}"><span>${/\.pdf$/i.test(f.path) ? '📕' : /\.(png|jpe?g|gif|webp|svg)$/i.test(f.path) ? '🖼' : '📄'} ${esc(f.path)}</span><a class="dl" href="/api/node-raw?id=${encodeURIComponent(n.id)}&path=${encodeURIComponent(f.path)}&dl=1" download title="${tr('Herunterladen', 'Download')}">⤓</a><i>${f.size < 1024 ? f.size + ' B' : Math.round(f.size / 1024) + ' KB'} · ${esc(new Date(f.at).toLocaleString(LOC(), { day: '2-digit', month: '2-digit', hour: '2-digit', minute: '2-digit' }))}</i></div>`).join('')}</div>` : '';
  const hasMore = older > 0 || n.openPoints.length > 0 || !!instr || decs.length > 0 || inResearch(n.id);
  // New: changes of the last 48 h (notes, summary …) – so work from chats/connector becomes visible
  const since = Date.now() - 48 * 3_600_000;
  const news = S().log.filter((l) => l.nodeId === n.id && Date.parse(l.at) > since && !/^(Lauf|Run) |Modell im Chat|Model in chat/.test(l.text)).slice(-4).reverse();
  const newsHtml = news.length ? `<div class="news"><div class="grp">${tr('Neu', 'New')}</div>${news.map((l) => `<div class="nw${newsOpen.has(l.at) ? ' open' : ''}" data-a="news" data-id="${esc(l.at)}"><i>${esc(new Date(l.at).toLocaleString(LOC(), { weekday: 'short', hour: '2-digit', minute: '2-digit' }))}</i> ${esc(l.text.replace(new RegExp(`^(${[OWNER_ID, ...OWNER_ALIASES].join('|')}): `), '').replace(/^[a-z0-9-]+: /, ''))}</div>`).join('')}</div>` : '';
  return `${newsHtml}${filesHtml}${n.summary ? `<div class="stand ${detailsOpen ? 'full' : ''}" data-a="details" title="${tr('Klicken: ganz lesen', 'Click: read in full')}">${md(n.summary)}</div>` : ''}
    ${recent}
    ${hasMore ? `<div class="more-btn" data-a="details">${detailsOpen ? CHEV.replace('M1 1l4 4 4-4', 'M1 5l4-4 4 4') : CHEV} ${[older ? tr(`${older} ältere Nachrichten`, `${older} older messages`) : '', n.openPoints.length ? tr(`${n.openPoints.length} offene Punkte`, `${n.openPoints.length} open points`) : '', decs.length ? tr(`${decs.length} Entscheidungen`, `${decs.length} decisions`) : '', instr ? tr('Arbeitsanweisung', 'Work instruction') : ''].filter(Boolean).join(' · ')}</div>` : ''}
    ${detailsOpen ? `<div class="details">
      ${instr ? `<div class="instr"><div class="grp">${tr('Arbeitsanweisung', 'Work instruction')} · ${esc(instr.at.slice(0, 10))} · ${esc(who(instr.by))} · <b class="lnk" data-a="instr">${tr('bearbeiten', 'edit')}</b></div>${md(instr.text).replace(/\n/g, '<br>')}</div>` : ''}
      ${whyHtml(n.id)}
      ${decHtml}
      ${n.openPoints.length ? `<div class="dop">${n.openPoints.map((p) => `<div>· ${md(p)}</div>`).join('')}</div>` : ''}
      ${older ? talkHtml((m) => f(m) && all.indexOf(m) < older, null, 200) : ''}
    </div>` : ''}`;
}

// Research memory (Zep): "why is this step here, what did we expect?" – only in the quant branches
let research: { enabled: boolean; roots: string[]; sent: number; queued: number } | null = null;
fetch('/api/research').then((r) => r.json()).then((x) => { research = x; }).catch(() => { research = null; });
const inResearch = (id: string) => !!research && [id, ...ancestors(S(), id)].some((x) => research!.roots.includes(x));
const whyRes = new Map<string, { q: string; busy?: boolean; error?: string; hits?: { kind: string; text: string; validAt?: string | null; invalidAt?: string | null; createdAt?: string | null }[] }>();
function whyHtml(id: string) {
  if (!inResearch(id)) return '';
  const r = whyRes.get(id);
  const d = (x?: string | null) => (x ? x.slice(0, 10) : '?');
  const body = !r ? '' : r.busy ? `<div class="mut">${tr('Sucht im Forschungsgedächtnis …', 'Searching the research memory …')}</div>`
    : r.error ? `<div class="mut">${esc(r.error)}</div>`
    : !r.hits?.length ? `<div class="mut">${tr('Nichts gefunden. Neue Schritte braucht Zep einige Sekunden bis Minuten.', 'Nothing found. Zep needs a few seconds to minutes for new steps.')}</div>`
    : `${r.hits.filter((h) => h.kind === 'episode').map((h) => `<div class="dec">${esc(h.text).replace(/\n/g, '<br>')}</div>`).join('')}${r.hits.some((h) => h.kind === 'fact') ? `<div class="grp">${tr('Fakten im Wissensnetz', 'Facts in the knowledge graph')}</div>${r.hits.filter((h) => h.kind === 'fact').map((h) => `<div class="wf${h.invalidAt ? ' old' : ''}">· ${esc(h.text)} <i>${tr('ab', 'from')} ${esc(d(h.validAt ?? h.createdAt))}${h.invalidAt ? ` · ${tr('überholt', 'superseded')} ${esc(d(h.invalidAt))}` : ''}</i></div>`).join('')}` : ''}`;
  return `<div class="why"><div class="grp">${tr('Warum? · Forschungsgedächtnis', 'Why? · research memory')}${research && !research.enabled ? tr(' (ZEP_API_KEY fehlt)', ' (ZEP_API_KEY missing)') : ''}</div><div class="row" style="gap:6px"><input id="why-q" placeholder="${tr('z. B. Warum steht diese Stufe hier, was haben wir erwartet?', 'e.g. Why is this stage here, what did we expect?')}" style="flex:1"><button data-a="why">${tr('Fragen', 'Ask')}</button></div>${body}</div>`;
}
async function askWhyUi(id: string, q: string) {
  if (!q.trim()) return;
  whyRes.set(id, { q, busy: true }); renderPop();
  try {
    const r = await fetch(`/api/why?id=${encodeURIComponent(id)}&q=${encodeURIComponent(q)}`); const j = await r.json();
    whyRes.set(id, r.ok ? { q, hits: j.hits ?? [] } : { q, error: String(j.error ?? r.status) });
  } catch (e) { whyRes.set(id, { q, error: String((e as Error).message ?? e) }); }
  if (sel?.kind === 'node' && sel.id === id) renderPop();
}

const newsOpen = new Set<string>();
const nodeFilesCache = new Map<string, { path: string; size: number; at: string }[]>();
async function loadNodeFiles(id: string) {
  try { const f = await (await fetch(`/api/node-files?id=${encodeURIComponent(id)}`)).json(); const old = JSON.stringify(nodeFilesCache.get(id)); nodeFilesCache.set(id, f); if (old !== JSON.stringify(f) && sel?.kind === 'node' && sel.id === id) renderPop(); } catch { /* */ }
}
async function openReader(id: string, path: string) {
  const r = await fetch(`/api/node-file?id=${encodeURIComponent(id)}&path=${encodeURIComponent(path)}`);
  const txt: string = r.ok ? await r.text() : String((await r.json()).error);
  const el = $('reader');
  el.innerHTML = `<div class="rdwrap"><div class="rtop"><b>${esc(path)}</b><i>${esc(nodeById(S(), id)?.title ?? id)}</i><span class="sp"></span><span class="ic" data-rd="copy" title="${tr('Text kopieren', 'Copy text')}">⧉</span><span class="ic" data-rd="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div><div class="rdbody">${/\.md$/i.test(path) ? txt.split('\n').map((l: string) => { const h = l.match(/^(#{1,6})\s+(.*)$/); if (h) return `<div class="rdh h${h[1].length}">${md(h[2])}</div>`; if (/^\s*(-{3,}|\*{3,})\s*$/.test(l)) return '<hr>'; return l.trim() ? `<div>${md(l)}</div>` : '<div class="rdgap"></div>'; }).join('') : `<pre>${esc(txt)}</pre>`}</div></div>`;
  (el as unknown as { _txt: string })._txt = txt;
  el.hidden = false;
}
/** Read a file of a mirrored node: the hub asks the owner's Mind for it, nothing is cached there. */
async function openRemoteReader(id: string, path: string) {
  const n = nodeById(S(), id);
  const el = $('reader');
  el.innerHTML = `<div class="rdwrap"><div class="rtop"><b>${esc(path)}</b><i>${esc(n?.title ?? id)}</i><span class="sp"></span><span class="ic" data-rd="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div><div class="rdbody"><div class="mut">${tr(`Wird bei ${esc(n?.remote?.origin ?? '?')} abgerufen …`, `Fetching from ${esc(n?.remote?.origin ?? '?')} …`)}</div></div></div>`;
  el.hidden = false;
  let txt: string;
  try {
    const r = await (await fetch(`/api/hub/file?id=${encodeURIComponent(id)}&path=${encodeURIComponent(path)}`)).json();
    txt = r.ok ? String(r.text ?? '') : String(r.text || r.error || tr('Nicht erreichbar.', 'Not reachable.'));
  } catch (e) { txt = String((e as Error).message ?? e); }
  el.innerHTML = `<div class="rdwrap"><div class="rtop"><b>${esc(path)}</b><i>${esc(n?.title ?? id)}</i><span class="sp"></span><span class="ic" data-rd="copy" title="${tr('Text kopieren', 'Copy text')}">⧉</span><span class="ic" data-rd="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div><div class="rdbody">${/\.md$/i.test(path) ? txt.split('\n').map((l: string) => { const h = l.match(/^(#{1,6})\s+(.*)$/); if (h) return `<div class="rdh h${h[1].length}">${md(h[2])}</div>`; if (/^\s*(-{3,}|\*{3,})\s*$/.test(l)) return '<hr>'; return l.trim() ? `<div>${md(l)}</div>` : '<div class="rdgap"></div>'; }).join('') : `<pre>${esc(txt)}</pre>`}</div></div>`;
  (el as unknown as { _txt: string })._txt = txt;
}

const askLink = new Set<string>(); // nodes whose chat link should be saved after the first open

/**
 * ↗ Open chat – one chat per node:
 * saved link → exactly that chat; otherwise on claude.ai/chatgpt.com a new chat with a prefilled
 * task or context, then have the link saved. Desktop apps only open the app (last used chat).
 */
async function openChat(nodeId: string, key?: string) {
  const s = S();
  const n = nodeById(s, nodeId)!;
  const p = n.agentProfile;
  // Mac bots without a chat member: open the subscription's own web chat (Claude unless the bot only uses Codex)
  const m: { runtime: string; model: string; chatModel?: string } = membersOf(nodeId).find((x) => x.runtime === 'chat') ?? { runtime: 'chat', model: membersOf(nodeId).length && membersOf(nodeId).every((x) => x.runtime === 'codex') ? 'chatgpt.com' : 'claude.ai' };
  const o = optOf(m);
  const go = async (target: { app?: string; url?: string; dock?: boolean }) => {
    const r = await fetch('/api/open', { method: 'POST', body: JSON.stringify(target) }).catch(() => null);
    if (!r?.ok && target.url) window.open(target.url, '_blank');
  };
  if (p?.chatUrl) {
    if (m.chatModel) note(tr(`Im Chat oben auf „${m.chatModel}“ stellen, falls noch nicht geschehen.`, `Switch the chat to "${m.chatModel}" at the top if you haven't already.`));
    return go({ url: p.chatUrl, dock: true } as { url: string });
  }
  if (o?.model === 'claude.ai' || o?.model === 'chatgpt.com') {
    const pend = key ?? chatPend.find((c) => c.nodeId === nodeId)?.key;
    const connOn = await fetch('/api/connector').then((r) => r.json()).then((c) => !!c.enabled).catch(() => false);
    let text: string;
    if (connOn) {
      // With connector: short start task – the chat fetches state and instructions itself.
      text = tr(`Du bist der Bot „${n.title}“ (Knoten ${nodeId}) in ${OWNER()}s Mind. Dieser Chat gehört nur zu diesem Bot.\n`
        + `1. Rufe über den Mind-Connector mind_brief mit node="${nodeId}" auf: Stand, Kurzlage, Grundregeln und Arbeitsanweisungen.\n`
        + `2. Lies mit mind_messages node="${nodeId}" den bisherigen Verlauf und prüfe mind_inbox auf offene Fragen an dich${pend ? ` (offen: ${pend})` : ''}; beantworte sie mit mind_reply.\n`
        + `3. Arbeite ab jetzt in diesem Chat als „${n.title}“: Änderungen nur über die Mind-Werkzeuge, Kurzlage als „+Befund → To-do“, nichts erfinden.\n`
        + `${m.chatModel || effortOf(nodeId) ? `Arbeitsweise: ${m.chatModel ? `Modell ${m.chatModel}` : ''}${m.chatModel && effortOf(nodeId) ? ', ' : ''}Denkstufe ${EFFORTS().find((e) => e[0] === effortOf(nodeId))?.[1]} – denke entsprechend ${effortOf(nodeId) === 'low' ? 'knapp und schnell' : 'gründlich'}.\n` : ''}`
        + `Antworte zum Start kurz mit deiner aktuellen Lage.`,
        `You are the bot "${n.title}" (node ${nodeId}) in ${OWNER()}'s Mind. This chat belongs only to this bot.\n`
        + `1. Call mind_brief via the Mind connector with node="${nodeId}": state, short status, ground rules and work instructions.\n`
        + `2. Read the history so far with mind_messages node="${nodeId}" and check mind_inbox for open questions to you${pend ? ` (open: ${pend})` : ''}; answer them with mind_reply.\n`
        + `3. From now on work in this chat as "${n.title}": changes only via the Mind tools, short status as "+finding → to-do", invent nothing.\n`
        + `${m.chatModel || effortOf(nodeId) ? `Way of working: ${m.chatModel ? `model ${m.chatModel}` : ''}${m.chatModel && effortOf(nodeId) ? ', ' : ''}reasoning level ${EFFORTS().find((e) => e[0] === effortOf(nodeId))?.[1]} – think accordingly ${effortOf(nodeId) === 'low' ? 'briefly and quickly' : 'thoroughly'}.\n` : ''}`
        + `Start by replying briefly with your current situation.`);
    } else {
      const body = pend ? await dgText({ cmd: 'task', args: [pend, 'online'] }) : await dgText({ cmd: 'show', args: [nodeId], as: OWNER_ID });
      text = tr(`Dieser Chat gehört zum Knoten „${n.title}“ (${nodeId}) in ${OWNER()}s Mind. Bleib in diesem Chat bei diesem Thema.\n\n${body}`, `This chat belongs to the node "${n.title}" (${nodeId}) in ${OWNER()}'s Mind. Stay on this topic in this chat.\n\n${body}`);
    }
    const base = o.model === 'claude.ai' ? 'https://claude.ai/new' : 'https://chatgpt.com/';
    // ChatGPT accepts a model via the URL (short name without spaces); Claude does not – switch it in the chat there.
    const gptModel = o.model === 'chatgpt.com' && m.chatModel && /^[\w.-]+$/.test(m.chatModel) && !/^auto$/i.test(m.chatModel) ? `&model=${encodeURIComponent(m.chatModel)}` : '';
    let url = `${base}?q=${encodeURIComponent(text)}${gptModel}`;
    if (url.length > 7000) { url = base; await copy(text, tr('Auftrag kopiert – im neuen Chat einfügen.', 'Task copied – paste it into the new chat.')); }
    await go({ url, dock: true } as { url: string });
    askLink.add(nodeId);
    note(tr('Neuer Chat für diesen Bot geöffnet (rechts). Link aus der Adresszeile unten im Fenster speichern – dann führt ↗ immer hierher.', 'New chat for this bot opened (right). Save the link from the address bar at the bottom of the window – then ↗ always leads here.'));
    renderPop();
    return;
  }
  await go(o?.open ?? { app: 'ChatGPT' });
  note(tr('Die Desktop-App zeigt den zuletzt benutzten Chat. Für einen eigenen Chat je Knoten: dort neuen Chat beginnen und seinen Link unter ⋯ → Chat-Link speichern.', 'The desktop app shows the last used chat. For a separate chat per node: start a new chat there and save its link under ⋯ → Save chat link.'));
}

function linkAskHtml(nodeId: string) {
  if (!askLink.has(nodeId) || nodeById(S(), nodeId)?.agentProfile?.chatUrl) return '';
  return `<div class="linkask"><div class="mut">${tr('Link dieses Chats speichern – dann öffnet ↗ immer genau diesen Chat:', 'Save this chat\'s link – then ↗ always opens exactly this chat:')}</div><div class="row"><input id="chatlink-inline" placeholder="${tr('https://chatgpt.com/c/… oder https://claude.ai/chat/… ↵', 'https://chatgpt.com/c/… or https://claude.ai/chat/… ↵')}"></div></div>`;
}

async function copy(text: string, msg: string) {
  try { await navigator.clipboard.writeText(text); note(msg); }
  catch { note(tr('Zwischenablage nicht verfügbar – Text im Browser öffnen.', 'Clipboard not available – open the text in the browser.')); }
}

async function dgText(body: Record<string, unknown>) {
  const r = await fetch('/api/dg', { method: 'POST', body: JSON.stringify({ args: [], node: null, actor: OWNER_ID, thread: '', depth: 0, ...body }) });
  return r.text();
}

function runtimeOf(id: string) {
  const prov = (nodeById(S(), id)?.agentProfile?.provider ?? '').toLowerCase();
  return prov.startsWith('anthropic') ? 'claude' : prov.startsWith('openai') ? 'codex' : RUNTIMES.find((r) => r !== 'standard' && prov.startsWith(r)) ?? 'standard';
}

function threadsOfEdge(edgeId: string) {
  return new Set(S().botMessages.filter((m) => m.edgeId === edgeId).map((m) => m.threadId));
}

const md = (t: string) => esc(t).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/`([^`]+)`/g, '<code>$1</code>');
const who = (id: string) => (id === OWNER_ID ? tr('Du', 'You') : id.startsWith('partner:') ? id.slice(8) : nodeById(S(), id)?.title ?? id);

function talkHtml(filter: (m: BotMessage) => boolean, botId: string | null, limit = 8) {
  const msgs = S().botMessages.filter(filter).slice(-limit);
  const threads = new Set(msgs.map((m) => m.threadId));
  const pending = liveRuns.filter((r) => r.status === 'läuft' && (threads.has(r.threadId) || r.nodeId === botId));
  if (!msgs.length && !pending.length && !chatPend.some((c) => c.nodeId === botId)) return '';
  let lastSec = msgs[0]?.section ?? 1;
  return `<div class="talk">${msgs.map((m) => `${(m.section ?? 1) !== lastSec ? `<div class="secdiv">${tr('Abschnitt', 'Section')} ${(lastSec = m.section ?? 1)}</div>` : ''}<div class="msg ${m.from === OWNER_ID ? 'me' : ''} ${m.kind}"><span>${m.kind === 'vorschlag' ? tr('Vorschlag · ', 'Proposal · ') : ''}${esc(who(m.from))}${m.to !== OWNER_ID && m.from !== OWNER_ID ? ` → ${esc(who(m.to))}` : ''}${m.runtime ? ` · ${esc(m.runtime)}` : ''}${m.about && m.about !== botId ? ` · ${tr('zu', 're')} ${esc(who(m.about))}` : ''}</span>${md(m.text)}${m.steps?.length ? `<div class="steps-t" data-steps="${m.id}">${CHEV} ${m.steps.length} ${tr('Schritte', 'steps')}</div>${openSteps.has(m.id) ? `<div class="steps">${m.steps.map((x) => `<div>${esc(x)}</div>`).join('')}</div>` : ''}` : ''}</div>`).join('')}
    ${pending.filter((r) => !/chat/.test(r.model + r.runtime)).map((r) => `<div class="msg pending live"><span>${esc(who(r.nodeId))} · ${esc(r.model || r.runtime)}</span><div class="spin"><i class="star">✻</i> <i class="word">${SPIN_WORDS()[spinIdx % SPIN_WORDS().length]}</i>…<b class="cancel" data-cancel="${r.id}" title="${tr('Lauf abbrechen', 'Cancel run')}">${tr('abbrechen', 'cancel')}</b></div>${r.steps?.length ? `<div class="step cur">${esc(activityLabel(r.steps.at(-1)?.text,getLang()))}</div>` : ''}</div>`).join('')}
    ${chatPend.filter((c) => threads.has(c.threadId) || c.nodeId === botId).map((c) => `<div class="msg pending"><span>${esc(who(c.nodeId))} · Chat${c.readonly ? tr(' · Vorschlag', ' · proposal') : ''}</span>${tr('wartet auf deinen Chat', 'waiting for your chat')}
      <div class="acts"><b data-ctask="${c.key}" title="${tr('Auftrag für Online-Chat kopieren', 'Copy task for online chat')}">⧉ ${tr('kopieren', 'copy')}</b><b data-copen="${c.nodeId}" title="${tr('Chat öffnen', 'Open chat')}">↗ ${tr('öffnen', 'open')}</b><b data-creply="${c.key}" title="${tr('Antwort aus dem Chat einfügen', 'Paste reply from the chat')}">↩ ${tr('Antwort', 'Reply')}</b><b data-cdrop="${c.key}" title="${tr('Diese wartende Frage verwerfen', 'Discard this waiting question')}">✕ ${tr('verwerfen', 'discard')}</b></div>
      ${replyKey === c.key ? `<textarea id="reply-text" placeholder="${tr('Antwort aus dem Chat einfügen · ⌘↵ senden', 'Paste reply from the chat · ⌘↵ to send')}"></textarea>` : ''}</div>`).join('')}</div>`;
}

function chefChainHtml(id: string) {
  const out: string[] = [];
  let c = chefOf(id);
  while (c) {
    const n = nodeById(S(), c)!;
    out.unshift(`<details class="chefins"><summary>${tr('Vorgabe von', 'Guideline from')} ${esc(n.title)}${n.instruction ? '' : tr(' – keine', ' – none')}</summary>${n.instruction ? md(n.instruction.text).replace(/\n/g, '<br>') : ''}</details>`);
    c = chefOf(c);
  }
  if (S().globalInstruction) out.unshift(`<details class="chefins"><summary>${tr('Grundregeln (alle Bots)', 'Ground rules (all bots)')}</summary>${md(S().globalInstruction!).replace(/\n/g, '<br>')}</details>`);
  return out.join('');
}

function nodeMenuHtml(id: string, isBot: boolean) {
  const kids = children(S(), id).length;
  if (nodeMenu === 'menu') return `<div class="menu dd">
    <div class="opt" data-a="child">${tr('Unterknoten anlegen', 'Create sub-node')}</div>
    ${kids ? `<div class="opt" data-a="fold">${collapsed.has(id) ? tr('Unterknoten zeigen', 'Show sub-nodes') : tr('Unterknoten einklappen', 'Collapse sub-nodes')}</div>` : ''}
    ${isBot ? `<div class="opt" data-a="instr">${tr('Arbeitsanweisung (≡)', 'Work instruction (≡)')}</div>` : ''}
    ${id === OWNER_ID ? '' : nodeById(S(), id)?.remote ? `<div class="opt" data-a="leave">${tr('Gespiegelten Ast verlassen', 'Leave mirrored branch')}</div>` : `<div class="opt" data-a="sharewith">${nodeById(S(), id)?.sharedAs ? tr('Geteilt ✓ · Teilen mit …', 'Shared ✓ · Share with …') : tr('Teilen mit …', 'Share with …')}</div>`}
    <div class="opt" data-a="reich">${tr('Reich · Arbeitsordner · privat', 'Realm · work folders · private')}${nodeById(S(), id)?.private ? ' 🔒' : ''}</div>
    <div class="opt" data-a="ctx">${tr('Kontext kopieren · im Chat weitermachen', 'Copy context · continue in chat')}</div>
    ${$('pop').classList.contains('sized') ? `<div class="opt" data-a="popreset">${tr('Fenstergröße zurücksetzen', 'Reset window size')}</div>` : ''}
    <div class="opt" data-a="arch">${tr('Chat-Auszug archivieren', 'Archive chat excerpt')}</div>
    ${isBot ? `<div class="opt" data-a="newsec">${tr('Neuer Gesprächsabschnitt', 'New conversation section')} (${tr('Abschnitt', 'Section')} ${nodeById(S(), id)?.agentProfile?.section ?? 1})</div><div class="opt" data-a="clink">${tr('Chat-Link des Bots', 'Bot chat link')}${nodeById(S(), id)?.agentProfile?.chatUrl ? ' ✓' : ''}</div>${nodeById(S(), id)?.agentProfile?.chatUrl ? `<div class="opt" data-a="newchat">${tr('Neuen Online-Chat beginnen (alten archivieren)', 'Start a new online chat (archive the old one)')}</div>` : ''}<div class="opt" data-a="bot">${tr('Agent entfernen', 'Remove agent')}</div>` : `<div class="opt" data-a="bot">${tr('Agent anlegen', 'Create agent')}</div>`}
  </div>`;
  if (nodeMenu === 'instr') return `<div class="form">${chefChainHtml(id)}<div class="grp">${tr('Arbeitsanweisung', 'Work instruction')} ${esc(nodeById(S(), id)?.title)}${nodeById(S(), id)?.instruction ? ` · ${esc(nodeById(S(), id)!.instruction!.at.slice(0, 10))} · ${esc(who(nodeById(S(), id)!.instruction!.by))}` : ''}</div><textarea id="instr-text" style="min-height:140px" placeholder="${tr(`Zweck, Prioritäten, Arbeitsweise, Qualitätsmaßstab, wann ${OWNER()} fragen, lokale Abweichungen`, `Purpose, priorities, way of working, quality bar, when to ask ${OWNER()}, local deviations`)}">${esc(nodeById(S(), id)?.instruction?.text ?? '')}</textarea><div class="row"><span class="sp"></span><button data-a="instr-save">${tr('Speichern', 'Save')}</button></div></div>`;
  if (nodeMenu === 'reich') {
    const n = nodeById(S(), id)!;
    const inh = inheritedDirs(id);
    const kids = descendants(S(), id).length;
    return `<div class="form"><div class="grp">${tr('Reich von', 'Realm of')} ${esc(n.title)}</div><div class="hint">${tr(`Der Bot darf hier alles (Bash, Python, Code, PDFs, Web): eigener Knoten${kids ? ` + ${kids} Unterknoten` : ''} und die Arbeitsordner. Außerhalb fragt er seinen Chef (dg request), ganz oben dich im Cockpit.`, `The bot may do anything here (bash, Python, code, PDFs, web): its own node${kids ? ` + ${kids} sub-nodes` : ''} and the work folders. Outside, it asks its boss (dg request), at the very top you in the cockpit.`)}</div>
      ${inh.length ? `<div class="hint">${tr('Geerbt', 'Inherited')}: ${inh.map((x) => `<code>${esc(x.d)}</code> (${tr('von', 'from')} ${esc(x.from)})`).join(', ')}</div>` : ''}
      <div class="grp">${tr('Arbeitsordner – gelten für den ganzen Ast, einer pro Zeile', 'Work folders – apply to the whole branch, one per line')}</div><textarea id="reich-dirs" style="min-height:70px" placeholder="~/Projects/my-app">${esc((n.workDirs ?? []).join('\n'))}</textarea>
      <div class="grp">${tr('Lesefreigaben – Knoten-IDs, deren Ordner dieser Ast lesen (nicht ändern) darf, durch Komma getrennt', 'Read grants – node ids whose folders this branch may read (not change), comma-separated')}</div><input id="reich-read" placeholder="node-id" value="${esc((n.readGrants ?? []).join(', '))}">
      <label class="row" style="gap:6px;cursor:pointer"><input type="checkbox" id="reich-priv" ${n.private ? 'checked' : ''}> ${tr('privat – Bots außerhalb dieses Asts sehen und lesen ihn nicht', 'private – bots outside this branch cannot see or read it')}</label>
      <div class="row"><span class="sp"></span><button data-a="reich-save">${tr('Speichern', 'Save')}</button></div></div>`;
  }
  if (nodeMenu === 'share') {
    const n = nodeById(S(), id)!;
    const sh = shareInfo?.shares.find((x) => x.own && x.rootId === id);
    const list = shareInfo ? (shareInfo.contacts.length ? shareInfo.contacts.map((c) => `<label class="row" style="gap:6px;cursor:pointer"><input type="checkbox" data-sharewith="${esc(c.id)}" ${sh?.memberIds?.includes(c.id) ? 'checked' : ''}> ${esc(c.name)} <span class="hint">${c.online ? '● online' : 'offline'}</span><span class="sp"></span><label style="gap:4px;cursor:pointer" title="${tr('Darf Zusammenfassung, offene Punkte, Kurzlage, Entscheidungen und Textdateien in diesem Ast ändern', 'May change summary, open points, short status, decisions and text files in this branch')}"><input type="checkbox" data-sharewrite="${esc(c.id)}" ${sh?.writers?.includes(c.id) ? 'checked' : ''}> <span class="hint">${tr('darf ändern', 'may change')}</span></label></label>`).join('')
      : `<div class="hint">${tr('Noch keine Verbindungen. Lade jemanden ein:', 'No connections yet. Invite someone:')}</div>`) : `<div class="hint">${shareErr ? esc(shareErr) : tr('Lädt …', 'Loading …')}</div>`;
    return `<div class="form"><div class="grp">${tr(`„${esc(n.title)}“ teilen mit`, `Share "${esc(n.title)}" with`)}</div>${list}
      ${shareInfo?.contacts.length ? `<div class="row"><span class="sp"></span><button data-a="sharewith-save">${tr('Speichern', 'Save')}</button></div>` : ''}
      <div class="grp">${tr('Neue Person', 'New person')}</div><div class="hint">${tr('Erzeugt einen Link (einmalig, 7 Tage). Wer ihn in seinem Mind unter Regeln → Hub einfügt, ist mit dir verbunden und erscheint hier.', 'Creates a link (single use, 7 days). Whoever pastes it in their Mind under Rules → Hub is connected with you and appears here.')}</div>
      ${linkOut ? `<div class="row"><input id="link-out" readonly value="${esc(linkOut)}"><button data-a="link-copy">${tr('Kopieren', 'Copy')}</button></div>` : `<div class="row"><button data-a="connect-link">${tr('Verbindungslink erzeugen', 'Create connection link')}</button></div>`}
      <div class="hint">${tr('Private Unteräste werden nie geteilt. Ohne „darf ändern“ sieht die andere Seite den Ast nur lesend und kann deinen Bot fragen.', 'Private sub-branches are never shared. Without "may change" the other side sees the branch read-only and can ask your bot.')}</div></div>`;
  }
  if (nodeMenu === 'uprompt') return `<div class="form"><div class="hint">${tr('Gilt für ↻ an allen Bots.', 'Applies to ↻ on all bots.')}</div><textarea id="uprompt-text" style="min-height:180px">${esc(S().updatePrompt ?? defaultUpdatePrompt())}</textarea><div class="row"><span class="hint" data-a="uprompt-reset" style="cursor:pointer">${tr('Standard wiederherstellen', 'Restore default')}</span><span class="sp"></span><button data-a="uprompt-save">${tr('Speichern', 'Save')}</button></div></div>`;
  if (nodeMenu === 'archive') return `<div class="form"><textarea id="arch-text" placeholder="${tr('Chat-Auszug einfügen', 'Paste chat excerpt')}"></textarea><div class="row"><input id="arch-link" placeholder="${tr('Link zum Chat (optional)', 'Link to the chat (optional)')}"><button data-a="arch-save">${tr('Archivieren', 'Archive')}</button></div></div>`;
  if (nodeMenu === 'link') return `<div class="form"><div class="row"><input id="chat-link" placeholder="${tr('https://claude.ai/chat/… oder chatgpt.com/c/…', 'https://claude.ai/chat/… or chatgpt.com/c/…')}" value="${esc(nodeById(S(), id)?.agentProfile?.chatUrl ?? '')}"><button data-a="clink-save">${tr('Speichern', 'Save')}</button></div></div>`;
  return '';
}

/**
 * Update the window without replacing unchanged parts: header row and input stay
 * the same DOM elements so clicks are not lost while bots are running.
 */
function setPop(pop: HTMLElement, html: string, same: boolean) {
  if (!same || !pop.children.length) { pop.innerHTML = html; return; }
  const tmp = document.createElement('div');
  tmp.innerHTML = html;
  const next = [...tmp.children] as HTMLElement[];
  const cur = [...pop.children] as HTMLElement[];
  if (next.length !== cur.length || next.some((n, i) => n.tagName !== cur[i].tagName || n.className.replace(/\bshow\b/, '') !== cur[i].className.replace(/\bshow\b/, ''))) { pop.innerHTML = html; return; }
  next.forEach((n, i) => {
    const c = cur[i];
    if (c.classList.contains('foot')) return; // never replace the input field
    if (n.outerHTML !== c.outerHTML) {
      if (c.classList.contains('body')) {
        // keep the short-status row (scroll state), swap the rest
        const top = c.scrollTop;
        c.innerHTML = n.innerHTML;
        c.scrollTop = top;
      } else c.replaceWith(n);
    }
  });
}

const okUsedToday = (id: string) => { const u = nodeById(S(), id)?.okUsed; return u?.day === new Date().toISOString().slice(0, 10) ? u.n : 0; };
/** "On OK I will …" – small, bold, dark grey at the top of the bot window; OK runs it. */
function okLineHtml(id: string) {
  const n = nodeById(S(), id)!;
  if (!n.okNext) return '';
  const busy = liveRuns.some((r) => r.nodeId === id && r.status === 'läuft');
  const q = n.okBudget ?? 0;
  return `<div class="okline" title="${tr(`Was ${esc(n.title)} tut, wenn du OK gibst (Stand ${esc(n.okNext.at.slice(0, 16).replace('T', ' '))})`, `What ${esc(n.title)} does when you give OK (as of ${esc(n.okNext.at.slice(0, 16).replace('T', ' '))})`)}"><span class="okl">${tr('Bei OK:', 'On OK:')}</span><b>${esc(n.okNext.text)}</b>${q ? `<i>${q - okUsedToday(id)}/${q}</i>` : ''}<span class="okbtn${busy ? ' off' : ''}" data-a="ok" title="${busy ? tr('Bot arbeitet gerade', 'Bot is working right now') : tr('Freigeben – der Bot führt das jetzt aus', 'Approve – the bot runs this now')}">OK</span></div>`;
}

function ownerRouteHtml(n:GraphNode){
 const s=S(),owner=root(s);
 const path=shortestContactRoutes(s,owner,n.id)[0];
 const current=[owner,...satelliteTrail];
 const active=connectionsView()&&current.at(-1)===n.id&&current.length>1&&current.every((id,i)=>i===0||s.edges.some(e=>!e.primary&&['FRIEND','KENNT','FAMILIE','EHE','ELTERNTEIL','VATER_VON'].includes(e.type)&&((e.from===current[i-1]&&e.to===id)||(e.to===current[i-1]&&e.from===id))))?current:path;
 return '<section class="person-section person-owner-route"><h4>'+tr('Weg zu dir','Path to you')+'</h4>'+
 (active?'<div class="owner-route-steps">'+active.map((id,i)=>i===0?'<b>'+esc(nodeById(s,id)?.title??id)+'</b>':(i===active.length-1?'<b>'+esc(n.title)+'</b>':'<button data-a="person-neighbour" data-person="'+esc(id)+'">'+esc(nodeById(s,id)?.title??id)+'</button>')).join('<span aria-hidden="true">→</span>')+'</div><small>'+ (active.length-1)+' '+tr('Verbindungen','connections')+'</small>':'<div class="hint">'+tr('Kein dokumentierter Verbindungspfad.','No documented connection path.')+'</div>')+'</section>';
}
type NoteReview={status:'working'|'ready'|'error'|'done';result?:NoteExtraction;error?:string;choices?:Record<string,string>;applied?:number[];topicsApplied?:boolean};
const noteReviews=new Map<string,NoteReview>();
const noteKey=(id:string,at:string)=>id+'|'+at;
function reviewFor(key:string):NoteReview|undefined{
 if(noteReviews.has(key))return noteReviews.get(key);
 try{const raw=localStorage.getItem('mind-note-review:'+key);if(raw){const v=JSON.parse(raw) as NoteReview;if(v.status==='working')v.status='error';if(v.result)v.result=validateNoteExtraction(v.result);noteReviews.set(key,v);return v;}}catch{}
 return undefined;
}
function setReview(key:string,r:NoteReview){
 noteReviews.set(key,r);
 try{localStorage.setItem('mind-note-review:'+key,JSON.stringify(r));}catch{}
}
function repaintNoteReview(id:string){if(sel?.kind==='node'&&sel.id===id)renderPop();}
async function analyzeContactNote(id:string,at:string){
 const n=nodeById(S(),id),o=n?.connectionObservations?.find(x=>x.at===at);if(!n||n.remote||!o)return;
 const key=noteKey(id,at);if(reviewFor(key)?.status==='working')return;
 setReview(key,{status:'working'});repaintNoteReview(id);
 try{
  const r=await fetch('/api/contact-note/analyze',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({subject:n.title,note:o.text}),signal:AbortSignal.timeout(125000)});
  const j=await r.json();if(!r.ok)throw Error(j.error??'Local AI unavailable');
  setReview(key,{status:'ready',result:validateNoteExtraction(j),choices:{},applied:[]});
 }catch(e){setReview(key,{status:'error',error:String(e)});}
 repaintNoteReview(id);
}
const foldContact=(x:string)=>x.normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase().trim();
function reviewHtml(n:GraphNode,o:{at:string;text:string}){
 const key=noteKey(n.id,o.at),r=reviewFor(key),attr=' data-note-at="'+esc(o.at)+'"';
 if(r?.status==='working')return '<small class="note-review-status">'+tr('Lokale KI analysiert …','Local AI analyzing …')+'</small>';
 const retry='<button data-a="note-analyze"'+attr+'>'+tr(r?.status==='error'?'Erneut auswerten':'Mit KI auswerten',r?.status==='error'?'Retry analysis':'Analyze with AI')+'</button>';
 if(!r||r.status==='error')return (r?.status==='error'?'<small class="note-review-status">'+tr('KI nicht verfügbar. Original gespeichert.','AI unavailable. Original saved.')+'</small>':'')+retry;
 if(!r.result)return retry;
 const contacts=localPeople(S()).filter(p=>p.id!==n.id).sort((a,b)=>a.title.localeCompare(b.title));
 const topics=r.result.topics;
 const rows=r.result.relations.map((rel,i)=>{
  if(r.applied?.includes(i))return '<small>'+esc(rel.name)+' · '+tr('Übernommen','Applied')+'</small>';
  const exact=contacts.filter(p=>foldContact(p.title)===foldContact(rel.name));
  const candidate=exact.length===1?exact[0].id:'';
  const chosen=r.choices?.[String(i)]??candidate;
  return '<div class="note-relation"><b>'+esc(rel.name)+' · '+esc(rel.relation==='KENNT'?tr('kennt','knows'):tr('Vater von','father of'))+'</b><small>„'+esc(rel.evidence)+'“</small><select data-note-choice="'+i+'"'+attr+'><option value="">'+tr('Kontakt eindeutig zuordnen','Identify contact')+'</option>'+contacts.map(p=>'<option value="'+esc(p.id)+'"'+(p.id===chosen?' selected':'')+'>'+esc(p.title)+'</option>').join('')+'</select><button data-a="note-approve-relation" data-note-index="'+i+'"'+attr+'>'+tr('Verbindung bestätigen','Confirm connection')+'</button></div>';
 }).join('');
 return '<div class="note-review"><strong>'+tr('KI-Vorschläge – bitte prüfen','AI suggestions – review')+'</strong>'+
 (topics.length?'<p>'+esc(topics.join(' · '))+'</p>'+(r.topicsApplied?'<small>'+tr('Themen übernommen','Topics applied')+'</small>':'<button data-a="note-approve-topics"'+attr+'>'+tr('Themen bestätigen','Confirm topics')+'</button>'):'')+
 (rows||'<small>'+tr('Keine eindeutigen Beziehungen erkannt.','No explicit relationships found.')+'</small>')+
 '</div>';
}
function personProfileHtml(n:GraphNode){
 if(n.remote?.network)return '<div class="mhead"><span class="ttl">'+esc(n.title)+'</span><span class="sp"></span><span class="ic path-icon" data-a="focus-path">⇥</span><span class="ic" data-a="close">×</span></div><div class="body person-body"><p>'+esc(n.connectionSkills?.[0]?.label??'')+'</p><p class="hint">'+esc('Shared by '+n.remote.origin+' · read only')+'</p>'+ownerRouteHtml(n)+'</div>';
 const s=S(),requests=n.connectionRequests??[],skills=[...new Set((n.connectionSkills??[]).map(k=>k.label))];
 const profile=n.connectionProfile;
 const headline=profile?.headline||skills.slice(0,3).join(' · ')||tr('Berufliches Profil noch offen','Professional profile still open');
 const related=s.edges.filter(e=>!e.primary&&['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type)&&(e.from===n.id||e.to===n.id)).map(e=>({id:e.from===n.id?e.to:e.from,edge:e}));
 related.sort((a,b)=>Number(b.id===n.connectionVia)-Number(a.id===n.connectionVia)||Number(b.id===satelliteTrail.at(-2))-Number(a.id===satelliteTrail.at(-2))||Number(b.id===root(s))-Number(a.id===root(s))||Number(b.edge.type==='FRIEND')-Number(a.edge.type==='FRIEND'));
 const personLink=(r:typeof related[number])=>{
   const name=nodeById(s,r.id)?.title??r.id;
   const context=r.edge.connectionContext?.at(-1)?.text??'';
   const relation=r.edge.type==='FRIEND'?tr('Freundschaft','Friendship'):r.edge.type==='EHE'?tr('Ehe','Marriage'):r.edge.type==='VATER_VON'||r.edge.type==='FAMILIE'||r.edge.type==='ELTERNTEIL'?tr('Familie','Family'):tr('Dokumentierte Verbindung','Documented connection');
   return '<button class="person-neighbour" data-a="person-neighbour" data-person="'+esc(r.id)+'" title="'+esc(context||relation)+'">'+esc(name)+'<small>'+esc(r.id===n.connectionVia?tr('Über diesen Kontakt · ','Via this contact · ')+relation:relation)+'</small></button>';
 };
 const result=requestResults?.personId===n.id?requestResults:null;
 const resultHtml=result?'<div class="person-matches">'+(result.matches.length?result.matches.map(m=>'<button class="person-match" data-a="request-route" data-target="'+esc(m.id)+'"><b>'+esc(m.title)+'</b><small>'+(m.paths.length?m.paths[0].length-1+tr(' Verbindungen',' connections'):tr('Kein bestätigter Weg','No confirmed path'))+'</small></button>').join(''):tr('Keine passenden Personen gefunden.','No matching people found.'))+'</div>':'';
 const focus='<span class="ic path-icon" data-a="focus-path" role="button" title="'+tr('Pfad fokussieren','Focus path')+'" aria-label="'+tr('Pfad fokussieren','Focus path')+'">⇥</span>';
 const day=(at?:string)=>at?new Date(at).toLocaleDateString(LOC(),{day:'numeric',month:'short',year:'numeric'}):'';
 const now=n.connectionNow,need=n.connectionNeed,past=n.connectionNowHistory??[],contact=n.connectionContact??{};
 const know=(r:typeof related[number])=>'<button class="person-know" data-a="person-neighbour" data-person="'+esc(r.id)+'" title="'+esc(r.edge.connectionContext?.at(-1)?.text||(r.id===n.connectionVia?tr('Über diesen Kontakt','Via this contact'):''))+'">'+esc(nodeById(s,r.id)?.title??r.id)+'</button>';
 const reach=([kind,label,icon,value]:string[])=>'<button class="person-reach-btn'+(value?'':' empty')+'" data-a="reach" data-kind="'+kind+'" title="'+esc(value?label+' · '+value:label+' – '+tr('noch nichts hinterlegt, Klick zum Eintragen','nothing stored yet, click to enter'))+'"><i>'+icon+'</i>'+esc(label)+'</button>';
 return '<div class="mhead"><span class="ttl" data-rename="'+esc(n.id)+'">'+esc(n.title)+'</span><span class="sp"></span>'+focus+(n.isBot?'<span class="ic act" data-a="update" title="'+tr('Neues suchen und Stand erneuern','Look for news and renew the status')+'">↻</span><span class="ic act" data-a="personbot" title="'+tr('Zum Bot dieses Kontakts','To this contact\'s bot')+'">🤖</span>':'<span class="ic act" data-a="mkbot" title="'+tr('Kontakt zum Bot aufwerten – er hält dich über diese Person auf dem Laufenden','Promote this contact to a bot – it keeps you up to date about this person')+'">+</span>')+'<span class="ic" data-a="big" title="'+tr('Vergrößern','Enlarge')+'">⤢</span><span class="ic" data-a="close" title="'+tr('Schließen','Close')+'">×</span></div>'+
 '<div class="person-now" data-a="now-edit" title="'+tr('Klick: Stand ändern','Click: change the status')+'">'+(now?esc(now.text)+'<small>'+esc(day(now.at))+'</small>':'<span class="open">'+esc(headline)+'</span><small>'+tr('Stand von heute noch offen','today\'s status still open')+'</small>')+'</div>'+
 '<div class="person-need'+(need?' has':'')+'" data-a="need-edit" title="'+tr('Klick: Bedarf ändern','Click: change the need')+'"><b>'+tr('Braucht','Needs')+'</b> '+(need?esc(need.text)+'<small>'+esc(day(need.at))+'</small>':requests.length?esc(requests.at(-1)!.text):'<span class="open">'+tr('nichts bekannt','nothing known')+'</span>')+'</div>'+
 '<div class="person-knows"><b>'+tr('Kennt','Knows')+'</b> '+(related.length?related.slice(0,8).map(know).join('')+(related.length>8?'<details><summary>+'+(related.length-8)+'</summary>'+related.slice(8).map(know).join('')+'</details>':''):'<span class="open">'+tr('noch keine bestätigte Verbindung','no confirmed connection yet')+'</span>')+'</div>'+
 '<div class="person-reach">'+[['mail','E-Mail','✉',contact.email??''],['whatsapp','WhatsApp','◔',contact.phone??''],['sms','SMS','▭',contact.phone??''],['call',tr('Anrufen','Call'),'✆',contact.phone??''],['linkedin','LinkedIn','in',contact.linkedin??'']].map(reach).join('')+'<span class="ic" data-a="reach-edit" title="'+tr('E-Mail und Nummer ändern','Change email and number')+'">✎</span></div>'+
 '<div class="body person-body">'+
 '<details class="person-section person-story"><summary>'+tr('Geschichte & Profil','History & profile')+'</summary>'+
 (past.length?'<section class="person-section"><h4>'+tr('Frühere Stände','Earlier statuses')+'</h4>'+past.slice().reverse().map(h=>'<p class="person-past"><small>'+esc(day(h.at))+'</small> '+esc(h.text)+'</p>').join('')+'</section>':'')+
 (profile?.bio?'<div class="person-bio">'+esc(profile.bio)+'</div>':'')+
 ownerRouteHtml(n)+
 (skills.length?'<section class="person-section person-plus"><h4><i>+</i> '+tr('Kompetenzen','Skills')+'</h4><div class="person-skill-tags">'+skills.slice(0,12).map(x=>'<span>'+esc(x)+'</span>').join('')+'</div></section>':'')+
 ((n.connectionObservations??[]).length?'<section class="person-section person-notes"><h4>'+tr('Notizen','Notes')+'</h4>'+n.connectionObservations!.slice(-3).reverse().map(o=>'<div class="note-entry"><p><small>'+esc(o.at.slice(0,10))+'</small> '+esc(o.text)+'</p>'+reviewHtml(n,o)+'</div>').join('')+'</section>':'')+
 '<div class="person-history">'+esc(n.summary||tr('Noch keine Angaben','No details yet'))+'</div>'+
 (profile?.source?'<p class="person-history">'+esc(profile.source)+'</p>':'')+
 '<div class="hint">'+tr('Kontaktursprung: ','Contact origin: ')+esc(n.connectionOrigin?.text??tr('Nicht dokumentiert','Not documented'))+'</div>'+
 ((n.connectionObservations??[]).length?'<details><summary>'+tr('Beobachtungen & Quellen','Observations & sources')+'</summary>'+n.connectionObservations!.map(o=>'<p><small>'+esc(o.at.slice(0,10))+'</small> '+esc(o.text)+'</p>').join('')+'</details>':'')+'</details>'+
 (requests.length?'<section class="person-section person-minus"><h4><i>−</i> '+tr('Gesuche','Requests')+'</h4>'+requests.map(q=>'<div class="person-request"><div>'+esc(q.text)+'</div>'+(q.simulation?'<small>'+tr('Simulation – keine echte Anfrage','Simulation – not a real request')+'</small>':'')+'<button data-a="request-activate" data-request="'+esc(q.id)+'">'+tr('Weg finden','Find a path')+'</button></div>').join('')+resultHtml+'</section>':'')+
 '<details class="person-section person-settings"><summary>'+tr('Gesuch hinzufügen','Add request')+'</summary><div class="row"><input id="person-request-input" placeholder="'+tr('Neue Anfrage …','New request …')+'"><button data-a="request-add">'+tr('Speichern','Save')+'</button></div></details>'+
 '<details class="person-section person-settings"><summary>'+tr('Skill-Farbe & Aktivität bearbeiten','Edit skill colour & activity')+'</summary><div class="row"><span class="skill-swatch" style="background:'+skillColor(primarySkill(n).sector,primarySkill(n).position)+'"></span><select id="person-sector">'+skillSectors.map(x=>'<option value="'+esc(x)+'"'+(x===primarySkill(n).sector?' selected':'')+'>'+esc(sectorName(x))+'</option>').join('')+'</select></div><div class="row"><input id="person-primary-skill" value="'+esc(n.connectionPrimarySkill??primarySkill(n).label)+'" placeholder="'+tr('Hauptskill','Main skill')+'"><button data-a="skill-save">'+tr('Speichern','Save')+'</button></div><div class="row"><select id="person-activity-kind"><option value="email">'+tr('E-Mail','Email')+'</option><option value="call">'+tr('Telefonat','Phone call')+'</option><option value="meeting">'+tr('Treffen','Meeting')+'</option><option value="message">'+tr('Nachricht','Message')+'</option><option value="reported">'+tr('Kürzlicher Kontakt','Recent contact')+'</option><option value="mention">'+tr('Erwähnung','Mention')+'</option><option value="research">'+tr('Recherche','Research')+'</option></select><button data-a="activity-add">'+tr('Heute erfassen','Log today')+'</button></div></details>'+
 '</div><div class="foot person-note-foot"><div class="livebar" id="livebar" hidden></div><div class="row ask"><textarea id="prompt" rows="2" placeholder="'+tr('Notiz zu ','Note on ')+esc(n.title)+' …" aria-label="'+tr('Notiz zum Kontakt','Note on the contact')+'"></textarea><button type="button" id="mic" data-a="mic" title="'+tr('Spracheingabe','Voice input')+'" aria-label="'+tr('Spracheingabe','Voice input')+'">🎤</button><button type="button" data-a="send" title="'+tr('Notiz speichern','Save note')+'" aria-label="'+tr('Notiz speichern','Save note')+'">↑</button></div></div>';
}
/** One click to the person: opens the owner's own mail, WhatsApp, messages or phone app. Missing details are asked for once and stored on the contact. */
async function reachPerson(id:string,kind:string,edit=false){
  const n=nodeById(S(),id);if(!n)return;
  const c=n.connectionContact??{},mail=kind==='mail';
  if(kind==='linkedin'){
    // LinkedIn: the profile address is stored once, then one click opens it.
    let link=c.linkedin;
    if(edit||!link){
      const v=prompt(tr(`LinkedIn-Profil von ${n.title} (Adresse):`,`LinkedIn profile of ${n.title} (address):`),link??'')?.trim();
      if(v===undefined)return;
      const full=v&&!/^https?:\/\//.test(v)?'https://'+v:v;
      if(full&&!/^https:\/\/([a-z]+\.)?linkedin\.com\//.test(full)){note(tr('Das ist keine LinkedIn-Adresse.','That is not a LinkedIn address.'));return;}
      n.connectionContact={...c,linkedin:full||undefined};await store.saveNow();renderPop();draw();
      link=full;if(edit||!full)return;
    }
    window.open(link,'_blank','noopener');return;
  }
  let value=mail?c.email:c.phone;
  if(edit||!value){
    const v=prompt(mail?tr(`E-Mail-Adresse von ${n.title}:`,`Email address of ${n.title}:`):tr(`Mobilnummer von ${n.title} (mit Ländervorwahl, z. B. +49 …):`,`Mobile number of ${n.title} (with country code, e.g. +49 …):`),value??'')?.trim();
    if(v===undefined)return;
    if(v&&(mail?!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(v):v.replace(/\D/g,'').length<6)){note(mail?tr('Das ist keine E-Mail-Adresse.','That is not an email address.'):tr('Das ist keine Telefonnummer.','That is not a phone number.'));return;}
    n.connectionContact={...c,[mail?'email':'phone']:v||undefined};await store.saveNow();renderPop();draw();
    value=v;if(edit||!v)return;
  }
  const digits=value.replace(/[^\d+]/g,'');
  const url=mail?'mailto:'+value:kind==='whatsapp'?'https://wa.me/'+digits.replace(/^\+/,'').replace(/^00/,''):kind==='sms'?'sms:'+digits:'tel:'+digits;
  if(kind==='whatsapp')window.open(url,'_blank','noopener');else location.href=url;
}
const popBack = () => { try { return localStorage.getItem('mind-pop-back') === '1'; } catch { return false; } };
/** What this node needs from the owner right now, first in the window; everything else is backstage. */
function popFocusHtml(n: GraphNode) {
  const b = n.blocker; if (!b) return '';
  const q = (b.question?.trim() || b.text).replace(/^Anfrage:\s*/i, '').replace(/\s(Empfehlung|Recommendation):\s[\s\S]*$/i, '');
  return `<div class="pfocus"><span class="pf-l">${tr('Braucht dich', 'Needs you')}</span><div class="pf-q">${esc(q)}</div><span class="pf-main" data-a="ck-at" title="${tr('Im Cockpit beantworten', 'Answer in the cockpit')}">${tr('Beantworten', 'Answer')}</span></div>`;
}
function renderPop() {
  if ((document.activeElement as HTMLElement | null)?.classList.contains('rename')) return; // renaming in progress
  const pop = $('pop');
  const s = S();
  const key = sel ? `${sel.kind}:${sel.id}` : '';
  const same = pop.dataset.key === key && !pop.hidden;
  const vals = new Map<string, string>();
  if (same) pop.querySelectorAll<HTMLInputElement>('input[id],textarea[id]').forEach((el) => vals.set(el.id, el.value));
  const inputFocusId = same ? (document.activeElement as HTMLElement | null)?.id || null : null;
  const keepScroll = (pop.querySelector('.body') as HTMLElement | null)?.scrollTop ?? 0;
  pop.dataset.key = key;
  let html = '';
  if (!sel) { pop.hidden = true; return; }
  if (sel.kind === 'node' && sel.id === root(s) && !ownerChat) { pop.hidden = true; return; }
  if (sel.kind === 'node') {
    const n = nodeById(s, sel.id);
    if (!n) { sel = null; pop.hidden = true; return; }
    if(showsProfile(n.id))html=personProfileHtml(n);else html = `${n.isBot ? modelHead(n.id) : `<div class="mhead"><span class="ttl" data-rename="${esc(n.id)}" title="${tr('Doppelklick: umbenennen', 'Double-click: rename')}">${esc(n.title)}</span>${chefOf(n.id) && !n.remote ? `<i class="eff">· ${tr('Chef', 'Boss')}: ${esc(nodeById(s, chefOf(n.id)!)?.title)}</i>` : ''}<span class="sp"></span><span class="ic act" data-a="mkbot" title="${tr('Agent für diesen Knoten anlegen', 'Create an agent for this node')}">+</span><span class="ic" data-a="big" title="${big ? tr('Verkleinern', 'Make smaller') : tr('Groß ansehen', 'View large')}">${big ? '⤡' : '⤢'}</span><span class="ic" data-a="nmenu" title="${tr('Mehr', 'More')}">⋯</span><span class="ic" data-a="min" title="${minimized ? tr('Wieder öffnen', 'Reopen') : tr('Minimieren', 'Minimize')}">${minimized ? '▢' : '–'}</span><span class="ic" data-a="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div>`}
      <button class="focus-action" data-a="focus-path">${tr(focusId===n.id?'Fokus aufheben':'Pfad fokussieren',focusId===n.id?'Exit focus':'Focus path')}</button>
      ${popFocusHtml(n)}
      ${n.isBot ? okLineHtml(n.id) : ''}
      ${bestHtml(n.id)}
      <div class="pback-t${popBack() ? ' on' : ''}" data-a="pop-back" title="${tr('Kurzlage, Stand, Entscheidungen, Dateien, Archiv', 'Short status, summary, decisions, files, archive')}">Backstage</div>
      ${n.isBot ? modelMenuHtml(n.id) : ''}
      ${nodeMenuHtml(n.id, !!n.isBot)}
      ${childInput ? `<div class="row"><input id="child-title" placeholder="${tr('Name des Unterknotens ↵', 'Name of the sub-node ↵')}"></div>` : ''}
      <div class="body">${n.remote ? mirrorHtml(n) : ''}<div class="mini" data-a="totop" title="${tr('Zur Kurzlage', 'To the short status')}">${miniLine(n.id)}</div>${linkAskHtml(n.id)}${todosHtml(n.id, !!n.isBot)}${detailsHtml(n)}${archiveHtml(n)}</div>
      ${n.isBot || n.remote ? `<div class="foot"><div class="livebar" id="livebar" hidden></div><div class="row ask"><input id="prompt" placeholder="${n.remote ? tr(`Nachricht an den Bot bei ${esc(n.remote.origin)}…`, `Message to the bot at ${esc(n.remote.origin)}…`) : tr(`Mit ${esc(n.title)} sprechen…`, `Talk to ${esc(n.title)}…`)}" autocomplete="off"><span class="ic" data-a="mic" id="mic" title="${tr('Spracheingabe', 'Voice input')}">🎤</span><span class="ic send" data-a="send" title="${tr('Senden (Enter)', 'Send (Enter)')}">↑</span></div></div>`
        : chefOf(n.id) ? `<div class="foot"><div class="livebar" id="livebar" hidden></div><div class="row ask"><input id="prompt" placeholder="${tr(`Frage zu ${esc(n.title)} an ${esc(nodeById(s, chefOf(n.id)!)?.title)}…`, `Question about ${esc(n.title)} to ${esc(nodeById(s, chefOf(n.id)!)?.title)}…`)}" autocomplete="off"><span class="ic" data-a="mic" id="mic" title="${tr('Spracheingabe', 'Voice input')}">🎤</span><span class="ic send" data-a="send" title="${tr('Senden (Enter)', 'Send (Enter)')}">↑</span></div></div>` : ''}`;
    pop.classList.toggle('focus', !popBack() && !showsProfile(n.id));
    pop.classList.toggle('big', big && !minimized);
    pop.classList.toggle('min', minimized);
  } else {
    const e = s.edges.find((x) => x.id === sel!.id);
    if (!e) { sel = null; pop.hidden = true; return; }
    const bot = responsibleBot(s, e.id);
    const prompts = s.branchPrompts.filter((p) => p.edgeId === e.id);
    const standing = prompts.filter((p) => p.kind === 'dauerhaft');
    const recent = prompts.filter((p) => p.kind === 'einmalig').slice(-3).reverse();
    html = `<div class="head"><span>${esc(nodeById(s, e.from)?.title)} → ${esc(nodeById(s, e.to)?.title)}</span><span>${bot ? `Bot: ${esc(nodeById(s, bot)?.title)}` : tr('kein Bot', 'no bot')} <span class="ic" data-a="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></span></div>
      <button class="focus-action" data-a="focus-path">${tr('Pfad fokussieren','Focus path')}</button>
      <div class="body">
        ${standing.length ? `<div class="chips">${standing.map(promptChip).join('')}</div>` : ''}
        ${talkHtml((m) => threadsOfEdge(e.id).has(m.threadId), bot)}
        ${!bot && recent.length ? `<div class="chips">${recent.map(promptChip).join('')}</div>` : ''}
      </div>
      ${menuOpen ? `<div class="menu">${s.promptPresets.map((t, i) => `<div data-preset="${i}">${esc(t)}</div>`).join('')}<div data-a="save-preset" style="color:var(--mut)">${tr('Eingabe als Vorlage speichern', 'Save input as template')}</div></div>` : ''}
      <div class="foot"><div class="livebar" id="livebar" hidden></div><div class="row ask">
        <input id="prompt" placeholder="${tr('Was soll der Bot auf dieser Branch tun?', 'What should the bot do on this branch?')}" autocomplete="off">
        <span class="ic" data-a="mic" id="mic" title="${tr('Spracheingabe', 'Voice input')}">🎤</span><span class="ic send" data-a="send" title="${tr('Senden (Enter)', 'Send (Enter)')}">↑</span>
        <span class="ic plus" data-a="plus" title="${tr('Vorlage als dauerhafte Anweisung für diese Branch', 'Template as a standing instruction for this branch')}">+</span>
      </div></div>`;
  }
  if(html.includes('class="focus-action"')&&html.includes('data-a="close"')){
    html=html.replace(/<button class="focus-action"[^>]*>[^<]*<\/button>/,'').replace(/<span class="ic" data-a="close"/,'<span class="ic path-icon" data-a="focus-path" role="button" title="'+tr('Pfad fokussieren','Focus path')+'" aria-label="'+tr('Pfad fokussieren','Focus path')+'">⇥</span><span class="ic" data-a="close"');
  }
  pop.classList.toggle('person-popup',sel.kind==='node'&&showsProfile(sel.id));
  if(sel.kind==='node'){const n=nodeById(s,sel.id);if(n?.isBot&&netPlane()&&n.id!==root(s)&&contactIds.has(n.id)&&!showsProfile(n.id))html+=`<div class="mut person-switch"><b class="lnk" data-a="personview">👤 ${tr('Kontaktprofil ansehen','View contact profile')}</b></div>`;}
  setPop(pop, html, same);
  if (sel.kind !== 'node') pop.classList.remove('min', 'big');
  pop.hidden = false;
  placePop();
  for (const [id, v] of vals) { const el = document.getElementById(id) as HTMLInputElement | null; if (el && !el.value) el.value = v; }
  const inp = (document.getElementById(inputFocusId ?? '') ?? (same || pop.classList.contains('person-popup') ? null : document.getElementById('prompt') ?? document.getElementById('child-title'))) as HTMLInputElement | null;
  inp?.focus();
  // Chat behaviour: scroll down on new messages or running work, at the top when opening (short status first)
  const body = pop.querySelector('.body') as HTMLElement | null;
  const mini = pop.querySelector('.mini') as HTMLElement | null;
  if (body && mini) { const upd = () => mini.classList.toggle('show', body.scrollTop > 60); body.onscroll = upd; setTimeout(upd, 0); }
  const count = S().botMessages.length + liveRuns.filter((r) => r.status === 'läuft').reduce((a, r) => a + 1 + (r.steps?.length ?? 0), 0);
  if (body) {
    if (same && count !== lastCount) body.scrollTop = body.scrollHeight;
    else if (same) body.scrollTop = keepScroll;
  }
  lastCount = count;
}

function commit(redraw = true) {
  store.save();
  if (redraw) draw(); else renderPop();
}

async function exportTask(taskId: string) {
  const t = S().agentTasks.find((x) => x.id === taskId);
  if (!t || store.backend !== 'datei') return;
  const r = await fetch(`/api/agent/tasks/${t.id}`, { method: 'POST', body: JSON.stringify({ markdown: taskMarkdown(S(), t), task: t }) });
  if (r.ok) { t.exportedPath = (await r.json()).path; store.save(); }
}

async function send(text: string, via: BranchPrompt['via']) {
  if (!sel || !text.trim()) return;
  const s = S();
  const edgeId = sel.kind === 'edge' ? sel.id : null;
  const mirror = sel.kind === 'node' && !!nodeById(s, sel.id)?.remote;
  const about = sel.kind === 'node' && !mirror && !nodeById(s, sel.id)?.isBot ? sel.id : null;
  const bot = sel.kind === 'node' ? (about ? chefOf(sel.id) : sel.id) : responsibleBot(s, sel.id);
  if (!bot) {
    s.branchPrompts.push({ id: `bp-${Date.now().toString(36)}`, edgeId: edgeId!, text: text.trim(), kind: 'einmalig', via, createdAt: new Date().toISOString(), botNodeId: null, taskId: null });
    note(tr('Notiert. Auf dieser Branch ist noch kein Bot – Knoten anklicken und „Bot“ einschalten.', 'Noted. There is no bot on this branch yet – click the node and switch on "Bot".'));
    return commit();
  }
  if (store.backend !== 'datei') { note(tr('Bots brauchen die lokale App-API (npm run dev).', 'Bots need the local app API (npm run dev).')); return; }
  await store.saveNow();
  let r: Response;
  try { r = await fetch('/api/bot/run', { method: 'POST', body: JSON.stringify({ nodeId: bot, text: text.trim(), edgeId, via, about }) }); }
  catch { setOffline(true); note(tr('Nicht gesendet: keine Verbindung zum App-Server. Mind auf dem Desktop starten.', 'Not sent: no connection to the app server. Start Mind on the desktop.')); return; }
  if (!r.ok) { note(tr(`Bot-Start fehlgeschlagen: ${await r.text()}`, `Bot start failed: ${await r.text()}`)); return; }
  const run = await r.json();
  if (via === 'stimme') voiceThreads.add(run.threadId);
  liveRuns.push(run);
  await refresh(true);
}

/** Fetches the new state when bots changed it, and reads out answers to spoken questions. */
let lastSig = '';
const runSig = () => liveRuns.map((r) => r.id + r.status + (r.steps?.length ?? 0)).join() + chatPend.map((c) => c.key).join();

function setOffline(off: boolean) {
  document.body.classList.toggle('offline', off);
  $('conn').hidden = !off;
}

// ───────── Cockpit (the owner's centre): blockers, On-OK list, autorun ─────────
let autoSt: { on: boolean; since: string | null; oks: number; idleHours: number; stopReason: string | null; queued: number; waiting?: string[] } | null = null;
const askOpen = new Set<string>();
const blkEdit = new Set<string>(); // blockers currently being edited in the cockpit
const ansOpen = new Set<string>();
const ckThread = (id: string) => `ck-${id}`;
const firstBit = (t: string, n = 150) => { const x = t.replace(/\*\*/g, '').replace(/\s+/g, ' ').trim(); return x.length > n ? x.slice(0, n - 1) + '…' : x; };
async function postJ(url: string, b: unknown, method = 'POST') { return (await fetch(url, { method, body: JSON.stringify(b) })).json(); }
function updateAutoChip() {
  let c = document.getElementById('auto-chip');
  if (!autoSt?.on) { c?.remove(); return; }
  if (!c) { const ca = document.createElement('a'); ca.href = '#'; c = ca; c.id = 'auto-chip'; c.addEventListener('click', (ev) => { ev.preventDefault(); doAct('auto', root(S())); }); $('hud').prepend(c); }
  c.textContent = `● AUTO · ${autoSt.oks} OKs`;
  c.title = tr(`Autorun läuft seit ${autoSt.since?.slice(11, 16)} – klicken zum Stoppen${autoSt.idleHours ? ` · stoppt nach ${autoSt.idleHours} h ohne Aktivität` : ' · unbegrenzt'}`, `Autorun running since ${autoSt.since?.slice(11, 16)} – click to stop${autoSt.idleHours ? ` · stops after ${autoSt.idleHours} h without activity` : ' · unlimited'}`);
}
async function doAct(a: string, id: string) {
  const s = S();
  const title = nodeById(s, id)?.title ?? id;
  const isRootAct = id === root(s);
  if (a === 'cockpit') { openCockpit(); return; }
  if (a === 'addchild') { childInput = true; collapsed.delete(id); sel = { kind: 'node', id }; renderPop(); setTimeout(() => (document.getElementById('child-title') as HTMLInputElement | null)?.focus(), 30); return; }
  if (a === 'remove') {
    const k = descendants(s, id).length;
    if (!confirm(tr(`„${title}“${k ? ` mit ${k} Unterknoten` : ''} entfernen?\n\nDer Ast kommt in den Papierkorb (Regeln → Papierkorb) und lässt sich dort wiederherstellen.`, `Remove "${title}"${k ? ` with ${k} sub-nodes` : ''}?\n\nThe branch goes to the trash (Rules → Trash) and can be restored there.`))) return;
    if (removeBranch(s, id, OWNER_ID)) { sel = null; commit(); note(tr(`„${title}“ entfernt – wiederherstellbar unter Regeln → Papierkorb.`, `"${title}" removed – restorable under Rules → Trash.`)); }
    return;
  }
  if (a === 'blockers') { openCockpit(); return; }
  if (a === 'ping') {
    const st = await (await fetch('/api/ping')).json().catch(() => null) as { phase: string | null } | null;
    const ph = st?.phase ?? null;
    if (ph === 'hin' || ph === 'zurück') { if (confirm(tr('Ein Vox läuft gerade. Stoppen?', 'A ping is running. Stop it?'))) { await postJ('/api/ping', { action: 'stop' }); note(tr('Vox stoppt nach den laufenden Bots.', 'Ping stops after the running bots.')); } return; }
    if (ph === 'lage' && confirm(voxText(tr('Der Census liegt bei dir.\n\nOK = Edictum – Handeln starten (Chefs entscheiden und verteilen Arbeit von oben nach unten).\nAbbrechen = stattdessen einen neuen Census starten.', 'The picture from the last ping is with you.\n\nOK = start Edictum – work (managers decide and delegate from the top down).\nCancel = start a new ping instead.')))) { const r = await postJ('/api/ping', { action: 'back' }); note(r?.text ?? tr('Edictum gestartet.', 'Way back started.')); return; }
    if (!confirm(voxText(tr('Vox · Census starten? Alle Bots aktualisieren sich, außen zuerst, Ebene für Ebene.', 'Start a ping? All bots update, outermost first, level by level.')))) return;
    const r = await postJ('/api/ping', { action: 'start', nodeId: root(s) }); note(r?.text ?? tr('Census gestartet.', 'Ping started.'));
    return;
  }
  if (a === 'auto') {
    if (autoSt?.on) { autoSt = await postJ('/api/auto', { on: false }, 'PUT'); note(tr(`Autorun gestoppt – ${autoSt?.oks ?? 0} OKs gegeben.`, `Autorun stopped – ${autoSt?.oks ?? 0} OKs given.`)); }
    else {
      const h = autoSt?.idleHours ?? 3;
      if (!confirm(tr(`Autorun starten?\n\nAlle Bots bekommen laufend OK und arbeiten ihr „Bei OK“ ab, bis du stoppst${h ? ` – oder automatisch nach ${h} h ohne Aktivität am Rechner` : ' (unbegrenzt!)'}.\nKostet Kontingent deiner Abos.`, `Start autorun?\n\nAll bots keep receiving OK and work through their "On OK" until you stop${h ? ` – or automatically after ${h} h without activity on the computer` : ' (unlimited!)'}.\nUses quota of your subscriptions.`))) return;
      autoSt = await postJ('/api/auto', { on: true, nodeId: root(s) }, 'PUT'); note(tr('Autorun läuft.', 'Autorun is running.'));
    }
    updateAutoChip(); render(); if (!$('cockpit').hidden) renderCockpit(); return;
  }
  const scope = a === 'sweep' ? 'zone' : a === 'zone' ? 'zone' : a === 'next' ? 'next' : 'self';
  if (scope === 'zone' && !confirm(tr(`${isRootAct ? 'Sweep über die ganze Karte' : `OK-Kaskade für „${title}“`}: alle Bots darin führen ihr „Bei OK“ aus (max. 3 gleichzeitig). Los?`, `${isRootAct ? 'Sweep over the whole map' : `OK cascade for "${title}"`}: all bots in it run their "On OK" (max. 3 at a time). Go?`))) return;
  await store.saveNow();
  const r = await postJ('/api/ok', { nodeId: id, scope });
  note(r.started.length ? tr(`OK an ${r.started.length} Bot${r.started.length > 1 ? 's' : ''}: ${r.started.map((x: string) => nodeById(S(), x)?.title).join(', ')}${r.skipped.length ? ` · ${r.skipped.length} ohne „Bei OK“ oder beschäftigt` : ''}`, `OK given to ${r.started.length} bot${r.started.length > 1 ? 's' : ''}: ${r.started.map((x: string) => nodeById(S(), x)?.title).join(', ')}${r.skipped.length ? ` · ${r.skipped.length} without "On OK" or busy` : ''}`) : tr('Kein Bot mit „Bei OK“ frei.', 'No bot with "On OK" available.'));
  refresh(true);
}
let ownerChat = false;
function openCockpit() {
  loadCleanup(); renderCockpit(); $('cockpit').hidden = false; }
let cockpitSig = '';
let ckAt = '', ckIdx = 0, ckMore = false; // focus view: the one matter shown, its position, its fold-out
const ckBack = () => { try { return localStorage.getItem('mind-ck-back') === '1'; } catch { return false; } };
function ckStep(d: number) { const ids = S().nodes.filter((n) => n.blocker).sort((a, b) => a.blocker!.at.localeCompare(b.blocker!.at)).map((n) => n.id); if (ids.length < 2) return; const i = Math.max(0, ids.indexOf(ckAt)); ckAt = ids[(i + d + ids.length) % ids.length]; ckMore = false; cockpitSig = ''; renderCockpit(); }
function renderCockpit() {
  const s = S();
  const r = root(s);
  const path = (id: string) => ancestors(s, id).filter((x) => x !== r).map((x) => nodeById(s, x)?.title).join(' › ');
  const blockers = s.nodes.filter((n) => n.blocker).sort((a, b) => a.blocker!.at.localeCompare(b.blocker!.at));
  const oks = s.nodes.filter((n) => n.isBot && n.okNext && n.id !== r);
  const running = liveRuns.filter((x) => x.status === 'läuft');
  const msgsOf = (id: string) => s.botMessages.filter((m) => m.threadId === ckThread(id));
  const lastOkAns = (id: string) => { const q = [...s.botMessages].reverse().find((m) => m.from === OWNER_ID && m.to === id && m.text === 'OK'); return q ? s.botMessages.find((m) => m.runId === q.runId && m.from === id && m.kind !== 'frage') ?? null : null; };
  const sig = JSON.stringify([blockers.map((b) => [b.id, b.blocker]), oks.map((b) => [b.id, b.okNext?.text, lastOkAns(b.id)?.id, msgsOf(b.id).length]), running.map((x) => x.id), autoSt, [...askOpen], [...ansOpen], [...blkEdit], (() => { try { return localStorage.getItem('mind-ck-rest'); } catch { return ''; } })(), ckAt, ckMore, ckBack()]);
  if (sig === cockpitSig && $('cockpit').innerHTML) return;
  cockpitSig = sig;
  const keep = new Map<string, string>(); $('cockpit').querySelectorAll<HTMLInputElement>('input[id]').forEach((i) => keep.set(i.id, i.value));
  const foc = (document.activeElement as HTMLElement | null)?.id ?? '';
  const waitingB = (id: string) => !!autoSt?.waiting?.includes(id);
  const busy = (id: string) => waitingB(id) || running.some((x) => x.nodeId === id);
  // Management = all nodes directly under the owner (vice bosses), bot or not
  const tops = children(s, r).map((id) => nodeById(s, id)!).filter(Boolean);
  const isMgmt = (id: string) => tops.some((t) => t.id === id);
  const mgmt = tops;
  const rest = oks.filter((n) => !isMgmt(n.id));
  const restOpen = (() => { try { return localStorage.getItem('mind-ck-rest') === '1'; } catch { return false; } })();
  const miniChat = (id: string, title: string) => `<div class="mini-chat">${msgsOf(id).slice(-4).map((m) => `<div class="${m.from === OWNER_ID ? 'me' : 'bot'}">${m.from === OWNER_ID ? '' : '↳ '}${esc(m.from === OWNER_ID ? m.text : firstBit(m.text, 400))}</div>`).join('')}${running.some((x) => x.nodeId === id && x.threadId === ckThread(id)) ? `<div class="bot mutd">${tr('denkt …', 'thinking …')}</div>` : ''}<div class="mrow"><input id="ck-${esc(id)}" data-ask="${esc(id)}" placeholder="${tr(`Kurze Rückfrage an ${esc(title)} …`, `Short follow-up to ${esc(title)} …`)}" autocomplete="off"><span data-c="asksend" data-id="${esc(id)}" title="${tr('Senden (Enter)', 'Send (Enter)')}">↑</span></div></div>`;
  const blkRow = (n: (typeof blockers)[number]) => {
    const ed = blkEdit.has(n.id); const isBot = !!n.isBot;
    return `<div class="citem blk"><div class="okrow"><span data-c="go" data-id="${esc(n.id)}" title="${tr('Zum Knoten springen', 'Jump to node')}"><b>${esc(n.title)}</b> <i>${esc(path(n.id))}</i></span><span class="sp"></span><span class="age">${esc(n.blocker!.at.slice(5, 16).replace('T', ' '))}</span>
      <span class="ib${ed ? ' on' : ''}" data-c="blkedit" data-id="${esc(n.id)}" title="${tr('Blocker-Text bearbeiten', 'Edit blocker text')}">✎</span>${isBot ? `<span class="ib${askOpen.has(n.id) ? ' on' : ''}" data-c="ask" data-id="${esc(n.id)}" title="${tr('Rückfrage an den Bot zu diesem Blocker', 'Ask the bot a follow-up about this blocker')}">💬</span>` : ''}<span class="ib" data-c="go" data-id="${esc(n.id)}" title="${tr('Zum Knoten springen', 'Jump to node')}">↗</span>${isBot ? `<span class="okbtn${busy(n.id) ? ' off' : ''}" data-c="blkdone" data-id="${esc(n.id)}" title="${tr('Erledigt – Blocker schließen und der Bot macht weiter', 'Done – close the blocker and the bot carries on')}">${busy(n.id) ? '…' : tr('✓ Erledigt', '✓ Done')}</span>` : ''}<span class="ib" data-c="blkdrop" data-id="${esc(n.id)}" title="${tr('Blocker schließen, ohne dem Bot etwas zu sagen', 'Close the blocker without telling the bot')}">✕</span></div>
      ${ed ? `<div class="mrow"><input id="blk-${esc(n.id)}" data-blk="${esc(n.id)}" value="${esc(n.blocker!.text)}" autocomplete="off"><span data-c="blksave" data-id="${esc(n.id)}" title="${tr('Speichern (Enter)', 'Save (Enter)')}">✓</span></div>` : `<div class="btxt" data-c="blkedit" data-id="${esc(n.id)}" title="${tr('Klicken zum Bearbeiten', 'Click to edit')}">${esc(n.blocker!.text)}</div>`}
      ${askOpen.has(n.id) ? miniChat(n.id, n.title) : ''}</div>`;
  };
  const okRow = (n: (typeof oks)[number]) => {
        const st = running.some((x) => x.nodeId === n.id) ? `<i class="spinner"></i>${tr('arbeitet', 'working')}` : waitingB(n.id) ? tr('wartet', 'waiting') : '';
        const ans = lastOkAns(n.id);
        const thr = msgsOf(n.id).slice(-4);
        return `<div class="citem"><div class="okrow"><span data-c="go" data-id="${esc(n.id)}"><b>${esc(n.title)}</b></span><span class="t">${esc(n.okNext!.text)}</span>${st ? `<span class="st">${st}</span>` : ''}<span class="ib${askOpen.has(n.id) ? ' on' : ''}" data-c="ask" data-id="${esc(n.id)}" title="${tr('Kurze Rückfrage zu diesem OK', 'Short follow-up about this OK')}">💬</span><span class="ib" data-c="go" data-id="${esc(n.id)}" title="${tr('Zum Bot springen – sehen, was er gerade macht', 'Jump to the bot – see what it is doing right now')}">↗</span><span class="okbtn${busy(n.id) ? ' off' : ''}" data-c="ok" data-id="${esc(n.id)}">${busy(n.id) ? '…' : 'OK'}</span>${askOpen.has(n.id) || ansOpen.has(n.id) ? `<span class="ib fold-row" data-c="fold" data-id="${esc(n.id)}" title="${tr('Einklappen (Kleinansicht)', 'Collapse (compact view)')}">▴</span>` : ''}</div>
          ${ans && !st ? `<div class="ans${ansOpen.has(n.id) ? ' open' : ''}" data-c="ans" data-id="${esc(n.id)}" title="${esc(ans.at.slice(11, 16))} – ${tr('klicken zum', 'click to')} ${ansOpen.has(n.id) ? tr('Einklappen', 'collapse') : tr('Aufklappen', 'expand')}">↳ ${esc(ansOpen.has(n.id) ? ans.text.replace(/\*\*/g, '') : firstBit(ans.text))}</div>` : ''}
          ${askOpen.has(n.id) ? miniChat(n.id, n.title) : ''}</div>`;
  };
  // Focus view: one matter at a time, switch through; everything else lives backstage.
  { const i = blockers.findIndex((b) => b.id === ckAt); ckIdx = i >= 0 ? i : Math.min(ckIdx, Math.max(0, blockers.length - 1)); ckAt = blockers[ckIdx]?.id ?? ''; }
  const back = ckBack();
  const focus = () => {
    const n = blockers[ckIdx]; if (!n) return `<div class="cfocus none"><div class="cf-q">${tr('Nichts braucht dich.', 'Nothing needs you.')}</div><div class="cf-src">${running.length ? tr(`${running.length} Läufe arbeiten von selbst.`, `${running.length} runs are working on their own.`) : tr('Kein Bot wartet auf dich.', 'No bot is waiting for you.')}</div></div>`;
    const full = (n.blocker!.question?.trim() || n.blocker!.text).replace(/^Anfrage:\s*/i, ''), cut = full.search(/\s(Empfehlung|Recommendation):\s/i);
    const q = cut > 0 ? full.slice(0, cut) : full, rec = n.blocker!.recommendation?.trim() || (cut > 0 ? full.slice(cut).replace(/^\s(Empfehlung|Recommendation):\s*/i, '') : '');
    const ed = blkEdit.has(n.id), isBot = !!n.isBot, id = esc(n.id), many = blockers.length > 1;
    // A decision ("Darf/Soll …?") gets its answer on the button; work for the owner's own hands keeps "Erledigt".
    const { decision, plain, short, other } = answerOf(n.blocker, q, rec, isBot, tr('Ja', 'Yes'), tr('Nein', 'No'));
    return `<div class="cfocus"><div class="cf-src"><span data-c="go" data-id="${id}" title="${tr('Zum Knoten springen', 'Jump to node')}">${esc(n.title)}</span>${path(n.id) ? ` · ${esc(path(n.id))}` : ''}</div>
      ${ed ? `<div class="mrow cf-edit"><input id="blk-${id}" data-blk="${id}" value="${esc(n.blocker!.text)}" autocomplete="off"><span data-c="blksave" data-id="${id}" title="${tr('Speichern (Enter)', 'Save (Enter)')}">✓</span></div>` : `<div class="cf-q">${esc(q)}</div>${rec && (!decision || plain) ? `<div class="cf-rec"><span>${tr('Empfehlung', 'Recommendation')}</span>${esc(rec)}</div>` : ''}`}
      ${!decision && n.blocker!.kind === 'handarbeit' && n.blocker!.answer ? `<div class="cf-hint">${esc(n.blocker!.answer)}</div>` : ''}<div class="cf-act">${decision
        ? `<span class="cf-main${busy(n.id) ? ' off' : ''} okbtn" data-c="blkans" data-a="rec" data-id="${id}" data-say="${esc(short)}" title="${esc(rec)}">${busy(n.id) ? '…' : esc(short)}</span><span class="cf-sec" data-c="blkans" data-a="other" data-id="${id}" data-say="${esc(other)}">${esc(other)}</span><span class="cf-sec${askOpen.has(n.id) ? ' on' : ''}" data-c="ask" data-id="${id}">${tr('Anders', 'Other')}</span>`
        : isBot ? `<span class="cf-main${busy(n.id) ? ' off' : ''} okbtn" data-c="blkdone" data-id="${id}" title="${tr('Erledigt – Blocker schließen und der Bot macht weiter', 'Done – close the blocker and the bot carries on')}">${busy(n.id) ? '…' : tr('Erledigt', 'Done')}</span><span class="cf-sec${askOpen.has(n.id) ? ' on' : ''}" data-c="ask" data-id="${id}">${tr('Rückfrage', 'Ask back')}</span>` : `<span class="cf-main" data-c="blkdrop" data-id="${id}">${tr('Erledigt', 'Done')}</span>`}${many ? `<span class="cf-sec" data-c="cknext" title="${tr('Nächstes Anliegen (→)', 'Next matter (→)')}">${tr('Später', 'Later')}</span>` : ''}<span class="sp"></span><span class="cf-sec${ckMore ? ' on' : ''}" data-c="ckmore" title="${tr('Weitere Möglichkeiten', 'More options')}">${tr('Mehr', 'More')}</span></div>
      ${decision && !plain && !ckMore ? `<div class="cf-hint">${tr('Empfohlen vom Bot · Begründung unter „Mehr“', 'Recommended by the bot · reasoning under "More"')}</div>` : ''}${decision && !plain && ckMore && rec ? `<div class="cf-rec"><span>${tr('Empfehlung', 'Recommendation')}</span>${esc(rec)}</div>` : ''}
      ${ckMore ? `<div class="cf-more"><span class="ib" data-c="blkedit" data-id="${id}">${tr('Text bearbeiten', 'Edit text')}</span><span data-c="go" data-id="${id}">${tr('Zum Knoten', 'To the node')}</span>${isBot ? `<span data-c="blkdrop" data-id="${id}" title="${tr('Blocker schließen, ohne dem Bot etwas zu sagen', 'Close the blocker without telling the bot')}">${tr('Still schließen', 'Close silently')}</span>` : ''}<span class="cf-when">${esc(n.blocker!.at.slice(5, 16).replace('T', ' '))}${n.blocker!.by ? ` · ${esc(n.blocker!.by)}` : ''}</span></div>` : ''}
      ${askOpen.has(n.id) ? miniChat(n.id, n.title) : ''}
      ${many ? `<div class="cf-pips"><span class="cf-arrow" data-c="ckprev" title="${tr('Vorheriges (←)', 'Previous (←)')}">‹</span>${blockers.map((b, i) => `<i class="${i === ckIdx ? 'on' : ''}" data-c="ckgoto" data-id="${esc(b.id)}" title="${esc(b.title)}"></i>`).join('')}<span class="cf-arrow" data-c="cknext" title="${tr('Nächstes (→)', 'Next (→)')}">›</span><span class="cf-count">${ckIdx + 1} / ${blockers.length}</span></div>` : ''}</div>`;
  };
  const ckBig = (() => { try { return localStorage.getItem('mind-ck-big') === '1'; } catch { return false; } })();
  const ckSize = (() => { try { const v = JSON.parse(localStorage.getItem('mind-ck-size') ?? 'null') as { w: number; h: number } | null; return v && v.w >= 300 && v.h >= 200 ? v : null; } catch { return null; } })();
  $('cockpit').innerHTML = `<div class="cwrap${ckBig ? ' big' : ckSize ? ' sized' : ''}" style="${!ckBig && ckSize ? `width:${ckSize.w}px;height:${ckSize.h}px` : ''}">
    <div class="rtop"><h2>Cockpit</h2><span class="sp"></span><span class="cf-sec${back ? ' on' : ''}" data-c="ckback" title="${tr('Bei OK, Autorun, Aufräumen und Werkzeuge', 'On OK, autorun, tidy up and tools')}">Backstage</span><span class="ic" data-c="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div>
    ${focus()}
    <div class="cback"${back ? '' : ' hidden'}>
    <div class="cf-tools"><span data-c="refresh-blockers" title="${tr('Alle Bots kurz fragen, ob sie dich brauchen', 'Briefly ask all bots whether they need you')}">${tr('Neu einholen', 'Collect again')}</span><span data-c="cleanup" title="${tr('Zusammenfassungen und Kurzlagen verdichten, Erledigtes schließen, Doppeltes zusammenführen – mit Vorschau', 'Condense summaries and short status, close finished items, merge duplicates – with preview')}">${tr('Aufräumen', 'Tidy up')}</span><span data-c="mchat" title="${tr(`Chat mit deinem ${OWNER()}-Bot öffnen`, `Open chat with your ${OWNER()} bot`)}">Chat</span><span data-c="big">${ckBig ? tr('Verkleinern', 'Make smaller') : tr('Groß ansehen', 'View large')}</span>${ckSize && !ckBig ? `<span data-c="resetsize">${tr('Größe zurücksetzen', 'Reset size')}</span>` : ''}</div>
    ${cleanReady() ? `<div class="csec"><div class="clabel">${tr('Aufräumen', 'Tidy up')} <b>${clean!.preview!.items.filter((x) => !(clean!.preview!.appliedIds ?? []).includes(x.id)).length}</b><span class="sp"></span><span class="cbtn" data-c="cleanup">${tr('Vorschau ansehen', 'View preview')}</span></div></div>` : ''}
    <div class="csec"><div class="clabel">${tr('Bei OK', 'On OK')} <b>${oks.length}</b><span class="sp"></span>${askOpen.size || ansOpen.size ? `<span class="cbtn" data-c="foldall" title="${tr('Alle Zeilen zurück in die Kleinansicht', 'All rows back to the compact view')}">${tr('Alle einklappen', 'Collapse all')}</span>` : ''}<span class="cbtn" data-c="fill" title="${tr('Bots ohne „Bei OK“ legen ihren nächsten Schritt fest (kurzer Lauf)', 'Bots without "On OK" decide their next step (short run)')}">${tr('Auffüllen', 'Fill up')}</span></div>
      <div class="oklist-scroll">${!tops.length ? '' : `
        <div class="cgroup"><span class="gname">Management</span><i>${mgmt.length} · ${tr('direkt unter dir', 'directly under you')}</i><span class="cbtn sm" data-c="addtop" title="${tr('Neuen Hauptast direkt unter dir anlegen', 'Create a new main branch directly under you')}">${tr('+ Knoten', '+ Node')}</span><span class="sp"></span>${mgmt.some((n) => n.isBot && n.okNext && !busy(n.id)) ? `<span class="cbtn dark sm" data-c="okgroup" data-g="m" title="${tr('Alle Vize-Bosse führen ihr „Bei OK“ aus', 'All vice bosses run their "On OK"')}">${tr('▶ Alle OK', '▶ All OK')}</span>` : ''}</div>
        ${mgmt.map((n) => n.isBot && n.okNext ? okRow(n as (typeof oks)[number]) : `<div class="citem idle"><div class="okrow"><span data-c="go" data-id="${esc(n.id)}"><b>${esc(n.title)}</b></span><span class="t mutd">${n.isBot ? (busy(n.id) ? '' : tr('noch kein „Bei OK“', 'no "On OK" yet')) : tr('kein Bot', 'no bot')}</span>${busy(n.id) ? `<span class="st"><i class="spinner"></i>${tr('arbeitet', 'working')}</span>` : ''}${n.isBot ? '' : `<span class="cbtn sm" data-c="mkbot" data-id="${esc(n.id)}" title="${tr('Agent für diesen Bereich anlegen (Sonnet, über dein Abo)', 'Create an agent for this area (Sonnet, via your subscription)')}">+ Agent</span>`}<span class="ib" data-c="go" data-id="${esc(n.id)}" title="${tr('Zum Knoten springen', 'Jump to node')}">↗</span></div></div>`).join('')}
        ${rest.length ? `<div class="cgroup rest" data-c="toggle-rest" title="${restOpen ? tr('Einklappen', 'Collapse') : tr('Aufklappen', 'Expand')}"><span class="gname">${restOpen ? '▾' : '▸'} ${tr('Weitere Bots', 'More bots')}</span><i>${rest.length}${rest.some((n) => busy(n.id)) ? ` · ${rest.filter((n) => busy(n.id)).length} ${tr('arbeiten', 'working')}` : ''}</i><span class="sp"></span>${restOpen && rest.some((n) => !busy(n.id)) ? `<span class="cbtn sm" data-c="okgroup" data-g="r" title="${tr('Alle weiteren Bots führen ihr „Bei OK“ aus', 'All further bots run their "On OK"')}">${tr('▶ Alle OK', '▶ All OK')}</span>` : ''}</div>
        ${restOpen ? rest.map(okRow).join('') : ''}` : ''}`}</div></div>
    <div class="csec"><div class="clabel">Autorun<span class="sp"></span>
      <select id="c-idle" title="${tr('Stoppt, wenn du so lange nicht am Rechner aktiv warst', 'Stops when you have not been active on the computer for this long')}">${[[1, '1 h'], [3, '3 h'], [8, '8 h'], [24, '24 h'], [0, tr('unbegrenzt', 'unlimited')]].map(([v, l]) => `<option value="${v}" ${autoSt?.idleHours === v ? 'selected' : ''}>${tr('stoppt nach', 'stops after')} ${l}${v ? tr(' ohne Aktivität', ' without activity') : ''}</option>`).join('')}</select>
      <span class="cbtn ${autoSt?.on ? 'hot' : 'dark'}" data-c="auto">${autoSt?.on ? tr('■ Stoppen', '■ Stop') : tr('∞ Starten', '∞ Start')}</span></div>
      <div class="mut">${autoSt?.on ? tr(`Läuft seit ${esc(autoSt.since?.slice(11, 16))} · ${autoSt.oks} OKs gegeben`, `Running since ${esc(autoSt.since?.slice(11, 16))} · ${autoSt.oks} OKs given`) : autoSt?.stopReason ? `${tr('Zuletzt', 'Last')}: ${esc(autoSt.stopReason)}` : tr('Aus. Gibt allen Bots laufend OK, bis du stoppst.', 'Off. Keeps giving all bots OK until you stop.')} · ${tr(`gerade ${running.length} Läufe${autoSt?.queued ? `, ${autoSt.queued} in der Warteschlange` : ''}`, `${running.length} runs right now${autoSt?.queued ? `, ${autoSt.queued} queued` : ''}`)}</div></div>
    </div>
  </div>`;
  const cw = $('cockpit').querySelector('.cwrap') as HTMLElement;
  let firstObs = true;
  new ResizeObserver(() => {
    if (firstObs) { firstObs = false; return; }
    if ($('cockpit').hidden || cw.offsetWidth < 300 || cw.classList.contains('big') || !cw.style.width) return;
    try { localStorage.setItem('mind-ck-size', JSON.stringify({ w: Math.round(cw.offsetWidth), h: Math.round(cw.offsetHeight) })); } catch { /* */ }
    cw.classList.add('sized');
  }).observe(cw);
  for (const [k, v] of keep) { const el = document.getElementById(k) as HTMLInputElement | null; if (el) el.value = v; }
  if (foc) (document.getElementById(foc) as HTMLInputElement | null)?.focus();
}
document.addEventListener('keydown', (ev) => { if ($('cockpit').hidden || ev.metaKey || ev.ctrlKey || ev.altKey || (ev.target as HTMLElement | null)?.closest('input,textarea,select,[contenteditable]')) return; if (ev.key === 'ArrowRight') { ev.preventDefault(); ckStep(1); } else if (ev.key === 'ArrowLeft') { ev.preventDefault(); ckStep(-1); } });
// only close if the click also started on the backdrop (not while drag-resizing)
let ckDownBackdrop = false;
$('cockpit').addEventListener('pointerdown', (ev) => { ckDownBackdrop = ev.target === $('cockpit'); });
$('cockpit').addEventListener('click', async (ev) => {
  const t = (ev.target as HTMLElement).closest('[data-c]') as HTMLElement | null;
  if (!t) { if (ev.target === $('cockpit') && ckDownBackdrop) $('cockpit').hidden = true; return; }
  const id = t.dataset.id ?? '';
  switch (t.dataset.c) {
    case 'close': $('cockpit').hidden = true; break;
    case 'cknext': ckStep(1); break;
    case 'ckprev': ckStep(-1); break;
    case 'ckgoto': ckAt = id; ckMore = false; cockpitSig = ''; renderCockpit(); break;
    case 'ckmore': ckMore = !ckMore; cockpitSig = ''; renderCockpit(); break;
    case 'ckback': try { localStorage.setItem('mind-ck-back', ckBack() ? '0' : '1'); } catch { /* */ } cockpitSig = ''; renderCockpit(); break;
    case 'mchat': $('cockpit').hidden = true; ownerChat = true; sel = { kind: 'node', id: root(S()) }; draw(); break;
    case 'big': { const b = !t.closest('.cwrap')!.classList.contains('big'); try { localStorage.setItem('mind-ck-big', b ? '1' : '0'); } catch { /* */ } cockpitSig = ''; renderCockpit(); break; }
    case 'resetsize': try { localStorage.removeItem('mind-ck-size'); } catch { /* */ } cockpitSig = ''; renderCockpit(); break;
    case 'go': $('cockpit').hidden = true; sel = { kind: 'node', id }; if (mode !== 'ltr' && planeOf(S(), id) !== plane && id !== root(S()) && !sharedOnPlane(S(), id) && !(overview() && pos.has(id))) { plane = Math.max(0, planeOf(S(), id)); } draw(); break;
    case 'ok': if (!t.classList.contains('off')) { const r = await postJ('/api/ok', { nodeId: id, scope: 'self' }); note(r.started.length ? tr(`${nodeById(S(), id)?.title}: OK gegeben – arbeitet.`, `${nodeById(S(), id)?.title}: OK given – working.`) : tr(`${nodeById(S(), id)?.title} arbeitet schon oder wartet.`, `${nodeById(S(), id)?.title} is already working or waiting.`)); await refresh(true); cockpitSig = ''; renderCockpit(); } break;
    case 'ask': if (askOpen.has(id)) askOpen.delete(id); else askOpen.add(id); cockpitSig = ''; renderCockpit(); (document.getElementById(`ck-${id}`) as HTMLInputElement | null)?.focus(); break;
    case 'ans': if (ansOpen.has(id)) ansOpen.delete(id); else ansOpen.add(id); cockpitSig = ''; renderCockpit(); break;
    case 'asksend': ckSend(id); break;
    case 'blkedit': if (blkEdit.has(id) && t.classList.contains('ib')) blkEdit.delete(id); else blkEdit.add(id); cockpitSig = ''; renderCockpit(); { const i = document.getElementById(`blk-${id}`) as HTMLInputElement | null; i?.focus(); i?.select(); } break;
    case 'blksave': blkSave(id); break;
    case 'blkdrop': { const n = nodeById(S(), id); if (!n?.blocker) break; delete n.blocker; touch(S(), id, 'bot', `${OWNER_ID}: ${tr('Blocker geschlossen (Cockpit).', 'Blocker closed (cockpit).')}`); blkEdit.delete(id); askOpen.delete(id); await store.saveNow(); note(tr(`${n.title}: Blocker geschlossen.`, `${n.title}: blocker closed.`)); cockpitSig = ''; renderCockpit(); draw(); break; }
    case 'blkans': {
      if (t.classList.contains('off')) break;
      const n = nodeById(S(), id); if (!n?.blocker) break;
      const say = t.dataset.say || '', asRec = t.dataset.a === 'rec', txt = n.blocker.question?.trim() || n.blocker.text, rec = n.blocker.recommendation?.trim() || '';
      delete n.blocker; touch(S(), id, 'bot', `${OWNER_ID}: ${tr('Blocker beantwortet', 'Blocker answered')} (${say}) – ${txt}`); blkEdit.delete(id); askOpen.delete(id);
      await store.saveNow();
      const msg = asRec ? tr(`Antwort von ${OWNER()} auf „${txt}“: ${say} – wie von dir empfohlen${rec ? ` (${rec})` : ''}. Der Blocker ist geschlossen – mach damit weiter.`, `Answer from ${OWNER()} to "${txt}": ${say} – as you recommended${rec ? ` (${rec})` : ''}. The blocker is closed – carry on with it.`) : tr(`Antwort von ${OWNER()} auf „${txt}“: ${say} – also entgegen deiner Empfehlung${rec ? ` (${rec})` : ''}. Der Blocker ist geschlossen – richte dich danach.`, `Answer from ${OWNER()} to "${txt}": ${say} – against your recommendation${rec ? ` (${rec})` : ''}. The blocker is closed – act accordingly.`);
      const r = await fetch('/api/bot/run', { method: 'POST', body: JSON.stringify({ nodeId: id, text: msg, threadId: ckThread(id), via: 'text' }) }).catch(() => null);
      note(r?.ok ? tr(`${n.title}: „${say}“ gesendet – Bot macht weiter.`, `${n.title}: "${say}" sent – bot carries on.`) : tr(`${n.title}: Blocker geschlossen, Bot konnte nicht gestartet werden.`, `${n.title}: blocker closed, bot could not be started.`));
      await refresh(true); cockpitSig = ''; renderCockpit(); draw(); break;
    }
    case 'blkdone': {
      if (t.classList.contains('off')) break;
      const n = nodeById(S(), id); if (!n?.blocker) break;
      const txt = n.blocker.text; delete n.blocker; touch(S(), id, 'bot', `${OWNER_ID}: ${tr('Blocker erledigt', 'Blocker done')} – ${txt}`); blkEdit.delete(id);
      await store.saveNow();
      const r = await fetch('/api/bot/run', { method: 'POST', body: JSON.stringify({ nodeId: id, text: tr(`Erledigt von ${OWNER()}: „${txt}“. Der Blocker ist geschlossen – mach damit weiter.`, `Done by ${OWNER()}: "${txt}". The blocker is closed – carry on with it.`), threadId: ckThread(id), via: 'text' }) }).catch(() => null);
      note(r?.ok ? tr(`${n.title}: Blocker erledigt – Bot macht weiter.`, `${n.title}: blocker done – bot carries on.`) : tr(`${n.title}: Blocker geschlossen, Bot konnte nicht gestartet werden.`, `${n.title}: blocker closed, bot could not be started.`));
      await refresh(true); cockpitSig = ''; renderCockpit(); draw(); break;
    }
    case 'fold': askOpen.delete(id); ansOpen.delete(id); cockpitSig = ''; renderCockpit(); break;
    case 'foldall': askOpen.clear(); ansOpen.clear(); cockpitSig = ''; renderCockpit(); break;
    case 'sweep': doAct('sweep', root(S())); break;
    case 'addtop': { const tl = prompt(tr('Name des neuen Hauptasts (direkt unter dir):', 'Name of the new main branch (directly under you):'))?.trim(); if (!tl) break; const n = addChild(S(), root(S()), tl); if (plane && plane < 3) n.plane = plane; await store.saveNow(); draw(); cockpitSig = ''; renderCockpit(); note(tr(`„${tl}“ angelegt.`, `"${tl}" created.`)); break; }
    case 'mkbot': { const n = nodeById(S(), id); if (!n || n.isBot) break; n.isBot = true; touch(S(), id, 'bot', tr('Agent angelegt (Cockpit).', 'Agent created (cockpit).')); await store.saveNow(); note(tr(`${n.title} ist jetzt ein Bot – „Auffüllen“ lässt ihn sein „Bei OK“ festlegen.`, `${n.title} is now a bot – "Fill up" lets it set its "On OK".`)); draw(); cockpitSig = ''; renderCockpit(); break; }
    case 'toggle-rest': if ((ev.target as HTMLElement).closest('[data-c=okgroup]')) break; try { localStorage.setItem('mind-ck-rest', localStorage.getItem('mind-ck-rest') === '1' ? '0' : '1'); } catch { /* */ } cockpitSig = ''; renderCockpit(); break;
    case 'okgroup': {
      const st = S(); const r0 = root(st);
      const topIds = new Set(children(st, r0));
      const ids = st.nodes.filter((n) => n.isBot && n.okNext && n.id !== r0 && (t.dataset.g === 'm') === topIds.has(n.id)).map((n) => n.id);
      if (!confirm(tr(`${t.dataset.g === 'm' ? 'Management' : 'Weitere Bots'}: ${ids.length} Bots führen ihr „Bei OK“ aus. Los?`, `${t.dataset.g === 'm' ? 'Management' : 'More bots'}: ${ids.length} bots run their "On OK". Go?`))) break;
      let n0 = 0; for (const id of ids) { const r = await postJ('/api/ok', { nodeId: id, scope: 'self' }); n0 += r.started.length; }
      note(tr(`OK an ${n0} Bots gegeben.`, `OK given to ${n0} bots.`)); await refresh(true); cockpitSig = ''; renderCockpit(); break;
    }
    case 'fill': { const r = await postJ('/api/ok-fill', { nodeId: root(S()) }); note(r.started.length ? tr(`${r.started.length} Bots legen ihr „Bei OK“ fest: ${r.started.map((x: string) => nodeById(S(), x)?.title).join(', ')}`, `${r.started.length} bots are setting their "On OK": ${r.started.map((x: string) => nodeById(S(), x)?.title).join(', ')}`) : tr('Alle Bots haben schon ein „Bei OK“ (oder arbeiten gerade).', 'All bots already have an "On OK" (or are working right now).')); refresh(true); break; }
    case 'refresh-blockers': doAct('blockers', root(S())); break;
    case 'cleanup': $('cockpit').hidden = true; openCleanup(); break;
    case 'auto': doAct('auto', root(S())); break;
  }
});
async function blkSave(id: string) {
  const inp = document.getElementById(`blk-${id}`) as HTMLInputElement | null;
  const n = nodeById(S(), id); const v = inp?.value.trim();
  if (!n?.blocker || !v) return;
  if (v !== n.blocker.text) { n.blocker = { ...n.blocker, text: v.slice(0, 600) }; touch(S(), id, 'bot', `${OWNER_ID}: ${tr('Blocker geändert', 'Blocker changed')} – ${v}`); await store.saveNow(); }
  blkEdit.delete(id); cockpitSig = ''; renderCockpit(); draw();
}
async function ckSend(id: string) {
  const inp = document.getElementById(`ck-${id}`) as HTMLInputElement | null;
  const q = inp?.value.trim();
  if (!inp || !q) return;
  inp.value = '';
  await store.saveNow();
  const r = await fetch('/api/bot/run', { method: 'POST', body: JSON.stringify({ nodeId: id, text: q, threadId: ckThread(id), via: 'text', brief: true }) }).catch(() => null);
  if (!r?.ok) { note(tr('Rückfrage konnte nicht gesendet werden.', 'Follow-up could not be sent.')); return; }
  await refresh(true); cockpitSig = ''; renderCockpit();
}
$('cockpit').addEventListener('keydown', (ev) => { const t = ev.target as HTMLInputElement; if (ev.key === 'Enter' && t.dataset.ask) { ev.preventDefault(); ckSend(t.dataset.ask); } if (ev.key === 'Enter' && t.dataset.blk) { ev.preventDefault(); blkSave(t.dataset.blk); } if (ev.key === 'Escape' && t.dataset.blk) { blkEdit.delete(t.dataset.blk); cockpitSig = ''; renderCockpit(); } if (ev.key === 'Escape') ev.stopPropagation(); });
$('cockpit').addEventListener('change', async (ev) => {
  const t = ev.target as HTMLSelectElement;
  if (t.id === 'c-idle') { autoSt = await postJ('/api/auto', { on: !!autoSt?.on, idleHours: Number(t.value) }, 'PUT'); cockpitSig = ''; renderCockpit(); }
});
$('reader').addEventListener('click', async (ev) => {
  const t = (ev.target as HTMLElement).closest('[data-rd]') as HTMLElement | null;
  if (!t) { if (ev.target === $('reader')) $('reader').hidden = true; return; }
  if (t.dataset.rd === 'close') $('reader').hidden = true;
  if (t.dataset.rd === 'copy') copy(($('reader') as unknown as { _txt: string })._txt, tr('Text kopiert.', 'Text copied.'));
});
// report activity (for the autorun stop when away)
let lastPing = 0;
for (const evn of ['pointermove', 'keydown', 'wheel']) addEventListener(evn, () => { if (Date.now() - lastPing > 60_000) { lastPing = Date.now(); fetch('/api/active', { method: 'POST' }).catch(() => {}); } }, { passive: true });

/** Apply language and owner name from the loaded state and refresh the static UI texts (called after every load). */
function applyLang() {
  const s = S();
  setLang(s.lang);
  setOwner(nodeById(s, root(s))?.title);
  document.documentElement.lang = getLang();
  $('map').setAttribute('aria-label', tr('Mind-Karte', 'Mind map'));
  $('rot-slider').setAttribute('aria-label', tr('Karte drehen', 'Rotate map'));
  const rb =document.getElementById('rules-btn');
  if (rb) { rb.textContent = tr('Regeln', 'Rules'); rb.title = tr('Aktualisieren-Prompt und Arbeitsanweisungen aller Bots', 'Update prompt and work instructions of all bots'); }
  const d3 = document.querySelector('#hud a[href="/3d.html"]') as HTMLElement | null;
  if (d3) d3.title = tr('Bisherige 3D-Ansicht mit allen Details', 'Previous 3D view with all details');
  const ul = document.getElementById('universe-link');
  if (ul) { ul.textContent = tr('Universum', 'Universe'); ul.title = tr('Mind als Universum durchfliegen – der ausgewählte Knoten bleibt ausgewählt', 'Fly through Mind as a universe – the selected node stays selected'); }
  const ro = document.getElementById('rotor');
  if (ro) ro.title = tr('Kreis drehen: Regler ziehen oder darüber scrollen · Doppelklick = zurück · auf der Karte: ⌥ + Ziehen', 'Rotate circle: drag the slider or scroll over it · double-click = reset · on the map: ⌥ + drag');
  const cn = document.getElementById('conn');
  if (cn) cn.innerHTML = tr('Keine Verbindung zum App-Server – bitte <b>Mind</b> auf dem Desktop starten. Eingaben werden danach nachgereicht.', 'No connection to the app server – please start <b>Mind</b> on the desktop. Input will be sent afterwards.');
}

let refreshInProgress=false;
function networkRenderSignature(s:GraphState){
  return JSON.stringify([people(s).map(n=>[n.id,n.title,n.connectionCloseness,n.connectionVia,n.connectionHighlight,n.connectionSector,n.connectionPrimarySkill,n.connectionProfile,n.connectionSkills,n.connectionActivity,n.connectionMind,n.remote?.network,n.remote?.online]),s.edges.filter(e=>!e.primary||contactIds.has(e.to)).map(e=>[e.from,e.to,e.type,e.primary])]);
}
async function refresh(force = false) {
  if(refreshInProgress&&!force)return;
  if (store.backend !== 'datei') return;
  refreshInProgress=true;
  try {
    const h = await fetch('/api/health').catch(() => null);
    if (!h || !h.ok) { setOffline(true); return; }
    if (!$('conn').hidden) { setOffline(false); if (store.dirty) await store.saveNow(); force = true; note(tr('Wieder verbunden.', 'Reconnected.')); }
    const prevBusy = liveRuns.filter((x) => x.status === 'läuft').map((x) => x.nodeId).sort().join();
    liveRuns = await (await fetch('/api/bot/runs')).json();
    if (liveRuns.filter((x) => x.status === 'läuft').map((x) => x.nodeId).sort().join() !== prevBusy) {if(connectionsView()&&!overview())renderPop();else render();}
    chatPend = await (await fetch('/api/chat/pending')).json();
    const prevAuto = JSON.stringify(autoSt);
    autoSt = await (await fetch('/api/auto')).json().catch(() => null);
    if (JSON.stringify(autoSt) !== prevAuto) { updateAutoChip(); if (sel?.kind === 'node' && sel.id === root(S())) render(); }
    if (!$('cockpit').hidden) renderCockpit();
    if (sel?.kind === 'node' && !$('pop').hidden) loadNodeFiles(sel.id);
    const { revision } = await (await fetch('/api/rev')).json();
    if ((force || revision > S().revision || store.conflict) && !store.dirty) {
      const before=connectionsView()?networkRenderSignature(S()):null;
      await store.reload();
      applyLang();
      if(before!==null&&before===networkRenderSignature(S()))renderPop();else draw();
      for (const m of S().botMessages) {
        if (m.kind !== 'frage' && m.to === OWNER_ID && !spokenMsgs.has(m.id) && (tts?.readAloud === 'immer' || (tts?.readAloud === 'stimme' && voiceThreads.has(m.threadId)))) {
          spokenMsgs.add(m.id);
          speak(m.text, m.from);
        }
      }
    } else if (!$('pop').hidden && runSig() !== lastSig) renderPop();
    renderGlobalAnswer();
    lastSig = runSig();
  } catch { /* server restarted */ } finally {refreshInProgress=false;}
}

const VOICE_KEY = 'quant-map-voice';
function germanVoices() {
  return speechSynthesis.getVoices().filter((v) => v.lang.toLowerCase().startsWith(getLang()));
}
/** Best available voice for the UI language: saved choice, else Premium/Enhanced/Siri, then Google, then the rest. */
function pickVoice(): SpeechSynthesisVoice | null {
  const vs = germanVoices();
  let saved: string | null = null;
  try { saved = localStorage.getItem(VOICE_KEY); } catch { /* */ }
  const chosen = saved ? vs.find((v) => v.name === saved) : null;
  if (chosen) return chosen;
  const rank = (v: SpeechSynthesisVoice) => (/premium|enhanced|neural|siri|erweitert/i.test(v.name) ? 3 : /google/i.test(v.name) ? 2 : /anna|petra|helena|markus|yannick/i.test(v.name) ? 1 : 0);
  return vs.sort((a, b) => rank(b) - rank(a))[0] ?? null;
}

let ttsAudio: HTMLAudioElement | null = null;
function speakSystem(text: string) {
  try {
    const u = new SpeechSynthesisUtterance(text.replace(/[*`#_]/g, '').slice(0, 900));
    u.lang = LOC();
    const v = pickVoice();
    if (v) u.voice = v;
    u.rate = 1.03;
    speechSynthesis.cancel();
    speechSynthesis.speak(u);
  } catch { /* no speech output */ }
}

/** Read aloud: AI voice via the local server (OpenAI/ElevenLabs), else system voice. */
/** nodeId: the bot that speaks (its own voice, if set); voice: preview of a voice that is not saved yet. */
async function speak(text: string, nodeId?: string, voice?: string) {
  try {
    const r = await fetch('/api/tts', { method: 'POST', body: JSON.stringify({ text, nodeId, voice }) });
    if (r.status === 200) {
      ttsAudio?.pause();
      ttsAudio = new Audio(URL.createObjectURL(await r.blob()));
      await ttsAudio.play();
      return;
    }
    if (r.status === 502) note(tr(`KI-Stimme nicht verfügbar: ${(await r.json()).error} – Systemstimme.`, `AI voice not available: ${(await r.json()).error} – system voice.`));
  } catch { /* offline → system voice */ }
  speakSystem(text);
}

// ───────── Rules: update prompt and work instructions in one place ─────────

function botTree(): { id: string; depth: number }[] {
  const s = S();
  const out: { id: string; depth: number }[] = [];
  const walk = (id: string, d: number) => {
    const n = nodeById(s, id)!;
    const nd = n.isBot ? d + 1 : d;
    if (n.isBot) out.push({ id, depth: d });
    children(s, id).forEach((c) => walk(c, nd));
  };
  walk(root(s), 0);
  return out;
}

let conn: { enabled: boolean; running: boolean; url: string; error: string; mcpUrl: string; fixed?: boolean; fixedHost?: string; lastOk?: string; fails?: number; urlChangedAt?: string } | null = null;

function connHtml() {
  if (!conn) return `<div class="mut">${tr('Connector wird geladen …', 'Loading connector …')}</div>`;
  const on = conn.enabled;
  return `<div class="rlabel">${tr('Connector für ChatGPT &amp; Claude online', 'Connector for ChatGPT &amp; Claude online')} <span>${tr('– sie lesen und schreiben direkt in Mind', '– they read and write directly in Mind')}</span></div>
    <div class="seg rseg"><span class="${on ? '' : 'on'}" data-r="conn" data-id="off">${tr('Aus', 'Off')}</span><span class="${on ? 'on' : ''}" data-r="conn" data-id="on">${tr('An (Tunnel)', 'On (tunnel)')}</span></div>
    ${on ? (conn.mcpUrl ? `<div class="rrow"><input id="r-mcp" readonly value="${esc(conn.mcpUrl)}"><b class="lnk" data-r="conn-copy">${tr('Kopieren', 'Copy')}</b></div>
      <div class="mut"><b>ChatGPT:</b> ${tr('Einstellungen → Apps &amp; Connectors → Erweitert → Entwicklermodus an → „Connector erstellen“ → diese URL, Authentifizierung „Keine“.', 'Settings → Apps &amp; Connectors → Advanced → turn on Developer mode → "Create connector" → this URL, authentication "None".')}<br>
      <b>Claude:</b> ${tr('Einstellungen → Connectors → „Benutzerdefinierten Connector hinzufügen“ → diese URL.', 'Settings → Connectors → "Add custom connector" → this URL.')}<br>
      ${conn.fixed ? tr(`Feste Adresse über deinen Cloudflare-Tunnel (${esc(conn.fixedHost)}) – bleibt immer gleich.`, `Fixed address via your Cloudflare tunnel (${esc(conn.fixedHost)}) – always stays the same.`) : tr('<b>Schnelltunnel:</b> Die Adresse ändert sich, wenn der Tunnel neu startet (Mind prüft alle 3 min und startet ihn bei Ausfall selbst neu). Dann hier neu kopieren und im Connector ersetzen – oder unten eine feste Adresse einrichten.', '<b>Quick tunnel:</b> The address changes when the tunnel restarts (Mind checks every 3 min and restarts it itself on failure). Then copy it again here and replace it in the connector – or set up a fixed address below.')} ${tr('Über den Connector gestartete Bots dürfen nicht am App-Code arbeiten.', 'Bots started via the connector must not work on the app code.')}</div>
      <div class="mut">${conn.lastOk ? tr(`Von außen erreichbar ✓ (geprüft ${esc(conn.lastOk.slice(11, 16))} UTC)`, `Reachable from outside ✓ (checked ${esc(conn.lastOk.slice(11, 16))} UTC)`) : tr('Erreichbarkeit wird geprüft …', 'Checking reachability …')}${conn.fails ? tr(` · ${conn.fails}× nicht erreichbar`, ` · ${conn.fails}× unreachable`) : ''} · <b class="lnk" data-r="conn-restart">${tr('Tunnel neu starten', 'Restart tunnel')}</b></div>
      <details class="mut" style="margin-top:6px"><summary style="cursor:pointer">${tr('Feste Adresse einrichten (Cloudflare-Tunnel)', 'Set up a fixed address (Cloudflare tunnel)')}</summary>
        ${tr('Cloudflare-Dashboard → Zero Trust → Networks → Tunnels → „Create tunnel“ (cloudflared) → Public Hostname z. B. <i>mind.deine-domain.de</i> → Service <i>http://127.0.0.1:5180</i>. Den Token aus dem Installationsbefehl hier eintragen:', 'Cloudflare dashboard → Zero Trust → Networks → Tunnels → "Create tunnel" (cloudflared) → Public hostname e.g. <i>mind.your-domain.com</i> → Service <i>http://127.0.0.1:5180</i>. Enter the token from the install command here:')}
        <div class="rrow"><input id="r-cfhost" placeholder="${tr('mind.deine-domain.de', 'mind.your-domain.com')}" value="${esc(conn.fixedHost ?? '')}"><input id="r-cftoken" placeholder="${tr('Tunnel-Token (eyJ…)', 'Tunnel token (eyJ…)')}" type="password"><button data-r="conn-fixed">${tr('Speichern', 'Save')}</button></div>
        ${conn.fixed ? `<b class="lnk" data-r="conn-unfix">${tr('Zurück zum Schnelltunnel', 'Back to quick tunnel')}</b>` : ''}</details>
      <div class="rrow"><b class="lnk" data-r="conn-rotate">${tr('Schlüssel erneuern', 'Renew key')}</b><span class="mut">${tr('(alte Adresse wird ungültig)', '(old address becomes invalid)')}</span></div>`
      : `<div class="mut">${conn.error ? esc(conn.error) : tr('Tunnel startet … (einige Sekunden)', 'Tunnel starting … (a few seconds)')}</div>`) : `<div class="mut">${tr('Aus: Mind ist nur auf diesem Mac erreichbar.', 'Off: Mind is only reachable on this Mac.')}</div>`}`;
}

// ───────── Aufräumen (cleanup with preview) ─────────
type CleanFields = { summary: string; openPoints: string[]; todos: { pos: string[]; neg: string[] } | null };
type CleanPreview = { at: string; status: string; done: number; total: number; items: { id: string; title: string; old: CleanFields; new: CleanFields; why: string }[]; errors: string[]; applied?: string; appliedIds?: string[] };
let clean: { preview: CleanPreview | null; running: boolean; nightly: boolean; undo?: { available: boolean; checkpointId?: string; reason?: string } } | null = null;
const cleanOff = new Set<string>();
let cleanTimer: ReturnType<typeof setTimeout> | null = null;
function archiveHtml(n: GraphNode) {
  if (!n.archive?.length) return '';
  return `<details class="archive"><summary>${tr('Archiv', 'Archive')} (${n.archive.length})</summary>${n.archive.slice().reverse().map((a) => `<div class="arch"><i>${esc(new Date(a.at).toLocaleString(LOC(), { day: '2-digit', month: '2-digit', year: '2-digit', hour: '2-digit', minute: '2-digit' }))}</i>${a.summary ? `<div>${md(a.summary)}</div>` : ''}${a.openPoints?.length ? `<div class="mut">${tr('Offene Punkte', 'Open points')}: ${a.openPoints.map(esc).join(' · ')}</div>` : ''}${a.todos ? `<div class="mut">${tr('Kurzlage', 'Short status')}: ${[...a.todos.pos.map((x) => '+' + x), ...a.todos.neg.map((x) => '−' + x)].map(esc).join(' · ')}</div>` : ''}</div>`).join('')}</details>`;
}
function cleanItemHtml(it: CleanPreview['items'][number]) {
  const gone = it.old.openPoints.filter((x) => !it.new.openPoints.includes(x));
  const added = it.new.openPoints.filter((x) => !it.old.openPoints.includes(x));
  const sumChanged = it.old.summary !== it.new.summary;
  return `<div class="cu-item${cleanOff.has(it.id) ? ' off' : ''}"><label class="row" style="gap:6px;cursor:pointer"><input type="checkbox" data-r="cu-tog" data-id="${esc(it.id)}" ${cleanOff.has(it.id) ? '' : 'checked'}> <b>${esc(it.title)}</b> <span class="mut">${esc(it.why)}</span></label>
    ${sumChanged ? `<div class="cu-cols"><div><div class="mut">${tr('Vorher', 'Before')} (${it.old.summary.length} ${tr('Zeichen', 'chars')})</div><div class="cu-old">${esc(it.old.summary.slice(0, 600))}${it.old.summary.length > 600 ? ' …' : ''}</div></div><div><div class="mut">${tr('Nachher', 'After')} (${it.new.summary.length})</div><div class="cu-new">${md(it.new.summary)}</div></div></div>` : ''}
    ${gone.length ? `<div class="mut">${tr('Offene Punkte → Archiv', 'Open points → archive')}: ${gone.map((x) => `<s>${esc(x)}</s>`).join(' · ')}</div>` : ''}
    ${added.length ? `<div class="mut">${tr('Zusammengeführt', 'Merged')}: ${added.map(esc).join(' · ')}</div>` : ''}
    ${JSON.stringify(it.old.todos) !== JSON.stringify(it.new.todos) && it.new.todos ? `<div class="mut">${tr('Kurzlage neu', 'New short status')}: ${[...it.new.todos.pos.map((x) => '+' + x), ...it.new.todos.neg.map((x) => '−' + x)].map(esc).join(' · ')}</div>` : ''}</div>`;
}
function cleanupHtml() {
  const c = clean; const p = c?.preview;
  const undoButton = c?.undo?.available && c.undo.checkpointId && !c.running ? `<button data-r="cu-undo">${tr('Aufräumen rückgängig', 'Undo tidy up')}</button>` : '';
  const head = `<div class="rtop"><h2>${tr('Aufräumen', 'Tidy up')}</h2><span class="sp"></span>${undoButton}<span class="ic" data-r="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div>
    <div class="mut">${tr('Verdichtet Zusammenfassungen und Kurzlagen zu Stichpunkten, schließt Erledigtes und führt Doppeltes zusammen. Nichts wird gelöscht: Altes kommt ins Archiv des Knotens. Geändert wird erst, wenn du bestätigst.', 'Condenses summaries and short status into bullet points, closes finished items and merges duplicates. Nothing is deleted: old content goes into the node archive. Nothing changes until you confirm.')}</div>
    <label class="row" style="gap:6px;cursor:pointer;margin:8px 0"><input type="checkbox" data-r="cu-nightly" ${c?.nightly ? 'checked' : ''}> ${tr('Jede Nacht (3 Uhr) eine neue Vorschau vorbereiten – übernommen wird weiterhin nur nach deiner Bestätigung', 'Prepare a new preview every night (3 am) – still applied only after your confirmation')}</label>`;
  if (!c) return `${head}<div class="mut">${tr('Lädt …', 'Loading …')}</div>`;
  if (c.running || p?.status === 'läuft') return `${head}<div class="rsec"><b>${tr('Vorschau wird erstellt', 'Building preview')} … ${p ? `${p.done}/${p.total}` : ''}</b><div class="mut">${tr('Ein Modell liest die Knoten abschnittsweise und schlägt Änderungen vor. Das dauert einige Minuten.', 'A model reads the nodes section by section and proposes changes. This takes a few minutes.')}</div></div>`;
  const start = `<button data-r="cu-start">${p ? tr('Neue Vorschau erstellen', 'Create new preview') : tr('Vorschau erstellen', 'Create preview')}</button>`;
  if (!p) return `${head}<div class="rrow">${start}</div>`;
  if (p.applied) return `${head}<div class="mut">${tr(`Zuletzt übernommen: ${new Date(p.applied).toLocaleString(LOC())}`, `Last applied: ${new Date(p.applied).toLocaleString(LOC())}`)}</div><div class="rrow">${start}</div>`;
  const open = p.items.filter((x) => !(p.appliedIds ?? []).includes(x.id));
  const on = open.filter((x) => !cleanOff.has(x.id)).length;
  return `${head}<div class="rrow"><b>${tr(`${open.length} Knoten mit Vorschlägen`, `${open.length} nodes with proposals`)}${p.appliedIds?.length ? tr(` · ${p.appliedIds.length} übernommen`, ` · ${p.appliedIds.length} applied`) : ''}</b><span class="mut">${tr('Stand', 'as of')} ${esc(new Date(p.at).toLocaleString(LOC(), { day: '2-digit', month: '2-digit', hour: '2-digit', minute: '2-digit' }))}${p.errors.length ? ` · ${p.errors.length} ${tr('Abschnitte fehlgeschlagen', 'sections failed')}` : ''}</span><span class="sp"></span><b class="lnk" data-r="cu-all">${tr('alle', 'all')}</b> · <b class="lnk" data-r="cu-none">${tr('keine', 'none')}</b></div>
    ${open.map(cleanItemHtml).join('') || `<div class="mut">${tr('Nichts aufzuräumen.', 'Nothing to tidy.')}</div>`}
    <div class="rrow" style="position:sticky;bottom:0;background:var(--bg,#fafaf7);padding:8px 0">${start}<span class="sp"></span>${open.length ? `<button data-r="cu-apply">${tr(`${on} übernehmen`, `Apply ${on}`)}</button>` : ''}</div>`;
}
async function loadCleanup() {
  try { clean = await (await fetch('/api/cleanup')).json(); } catch { clean = null; }
  if ($('rules').dataset.mode === 'cleanup' && !$('rules').hidden) { const w = $('rules').querySelector('.rwrap'); if (w) w.innerHTML = cleanupHtml(); }
  if (cleanTimer) clearTimeout(cleanTimer);
  if (clean?.running || clean?.preview?.status === 'läuft') cleanTimer = setTimeout(loadCleanup, 4000);
}
const cleanReady = () => !!clean?.preview && clean.preview.status === 'fertig' && !clean.preview.applied && clean.preview.items.some((x) => !(clean!.preview!.appliedIds ?? []).includes(x.id));
function openCleanup() {
  $('rules').dataset.mode = 'cleanup';
  $('rules').innerHTML = `<div class="rwrap">${cleanupHtml()}</div>`;
  $('rules').hidden = false;
  loadCleanup();
}

let shareInfo: { contacts: { id: string; name: string; online: boolean }[]; shares: { id: string; rootId: string; own: boolean; memberIds?: string[]; writers?: string[] }[] } | null = null;
let shareErr = '';
let linkOut = '';
let hub: { privateSync?: string; configured: boolean; enabled: boolean; url: string; connected: boolean; error: string; mcpUrl: string; shares: { id: string; title: string; own: boolean; owner: string; members: string[]; ownerOnline: boolean }[] } | null = null;
function hubHtml() {
  const h = hub;
  const head = `<div class="rlabel">${tr('Hub', 'Hub')} <span>${tr('– verbindet Mind mit dem Internet (Connector ohne Tunnel) und mit anderen Minds (geteilte Äste)', '– connects Mind to the internet (connector without tunnel) and to other Minds (shared branches)')}</span></div>`;
  if (!h) return `${head}<div class="mut">${tr('Wird geladen …', 'Loading …')}</div>`;
  const join = `<div class="rrow"><input id="r-join" placeholder="${tr('Link von einem anderen Mind einfügen (https://…#…)', 'Paste a link from another Mind (https://…#…)')}"><button data-r="hub-join">${tr('Annehmen', 'Accept')}</button></div>`;
  if (!h.configured || !h.enabled) return `${head}<div class="rrow"><input id="r-hub-url" placeholder="https://…up.railway.app" value="${esc(h.url)}"><input id="r-hub-key" type="password" placeholder="${tr('Hub-Schlüssel', 'Hub key')}"><button data-r="hub-save">${tr('Verbinden', 'Connect')}</button></div>
    <div class="mut">${tr('Oder mit einer Einladung beitreten – dann braucht es keinen Hub-Schlüssel:', 'Or join with an invitation – then no hub key is needed:')}</div>${join}`;
  const shares = h.shares.length ? h.shares.map((x) => `<div class="rrow"><b>${esc(x.title)}</b><span class="mut">${x.own ? tr(`geteilt mit ${esc(x.members.join(', ') || 'noch niemandem')}`, `shared with ${esc(x.members.join(', ') || 'nobody yet')}`) : tr(`von ${esc(x.owner)}${x.ownerOnline ? '' : ' · offline'}`, `from ${esc(x.owner)}${x.ownerOnline ? '' : ' · offline'}`)}</span></div>`).join('') : `<div class="mut">${tr('Noch keine geteilten Äste. Teilen: ⋯ im Knotenfenster → „Ast mit anderem Mind teilen“.', 'No shared branches yet. To share: ⋯ in the node window → "Share branch with another Mind".')}</div>`;
  return `${head}<div class="mut">${esc(h.url)} · ${h.connected ? tr('verbunden ✓', 'connected ✓') : tr('nicht verbunden', 'not connected')}${h.error ? ` · ${esc(h.error)}` : ''}</div>
    ${h.privateSync && h.privateSync !== 'disabled' ? `<div class="rrow"><button data-r="owner-web">${tr('Odeon Cloud öffnen', 'Open Odeon Cloud')}</button><span>State-Sync · ${esc(h.privateSync)}</span></div>` : ''}
    <div class="rrow"><input id="r-hub-mcp" readonly value="${esc(h.mcpUrl)}"><b class="lnk" data-r="hub-copy">${tr('Connector-Adresse kopieren', 'Copy connector address')}</b></div>
    <div class="mut">${tr('Diese Adresse in Claude bzw. ChatGPT als Connector eintragen (statt der Tunnel-Adresse). Sie bleibt gleich, solange der Hub läuft.', 'Enter this address as the connector in Claude or ChatGPT (instead of the tunnel address). It stays the same as long as the hub runs.')}</div>
    <div class="rlabel" style="margin-top:10px">${tr('Verbindungen', 'Connections')}</div>
    <div id="r-contacts" class="mut">${hubContacts ? (hubContacts.length ? hubContacts.map((c) => `${esc(c.name)} ${c.online ? '●' : '○'}`).join(' · ') : tr('noch keine', 'none yet')) : '…'}</div>
    <div class="rrow"><button data-r="hub-connect">${tr('Mind verbinden – Link erzeugen', 'Connect a Mind – create link')}</button>${hubLink ? `<input id="r-link" readonly value="${esc(hubLink)}">` : ''}</div>
    ${join}
    <div class="rlabel" style="margin-top:10px">${tr('Geteilte Äste', 'Shared branches')}</div>${shares}`;
}
let hubContacts: { id: string; name: string; online: boolean }[] | null = null;
let hubLink = '';
async function loadHub() {
  try { hub = await (await fetch('/api/hub')).json(); } catch { hub = null; }
  if (hub?.enabled) { try { hubContacts = (await (await fetch('/api/hub/contacts')).json()).contacts ?? []; } catch { hubContacts = null; } }
  const el = document.getElementById('r-hub'); if (el) el.innerHTML = hubHtml();
}
let lastMirrorSync = 0;
function mirrorHtml(n: GraphNode) {
  const r = n.remote!;
  if (Date.now() - lastMirrorSync > 15_000) { lastMirrorSync = Date.now(); fetch('/api/hub/sync', { method: 'POST' }).catch(() => {}); }
  const files = r.files?.length
    ? `<div class="files"><div class="grp">${tr(`Dateien bei ${esc(r.origin)}`, `Files at ${esc(r.origin)}`)}</div>${r.files.slice(0, 30).map((f) => `<div class="file" data-a="readremotefile" data-id="${esc(f)}" title="${tr('Klicken zum Lesen – wird bei Bedarf dort abgerufen', 'Click to read – fetched from there on demand')}"><span>📄 ${esc(f)}</span></div>`).join('')}</div>`
    : '';
  const msgs = r.msgs?.length ? `<div class="mut" style="margin-top:4px">${r.msgs.slice(-3).map((m) => `<div><b>${esc(m.from)}:</b> ${esc(m.text.slice(0, 220))}</div>`).join('')}</div>` : '';
  const how = r.canWrite
    ? tr(`Du darfst hier ändern. Änderungen gehen an das Mind von ${esc(r.origin)} und kommen von dort zurück${r.online ? '' : ' – gerade offline, sie warten'}. Deine Nachricht unten geht an den Bot dort.`,
      `You may make changes here. They go to ${esc(r.origin)}'s Mind and come back from there${r.online ? '' : ' – offline right now, they will wait'}. Your message below goes to the bot there.`)
    : tr(`Nur lesen. Deine Nachricht unten geht an den Bot bei ${esc(r.origin)}.`, `Read only. Your message below goes to the bot at ${esc(r.origin)}.`);
  return `<div class="mirror"><b>${tr(`Gespiegelt aus dem Mind von ${esc(r.origin)}`, `Mirrored from ${esc(r.origin)}'s Mind`)}</b> · ${tr('Stand', 'as of')} ${esc(new Date(r.at).toLocaleString(LOC(), { day: '2-digit', month: '2-digit', hour: '2-digit', minute: '2-digit' }))}${r.online ? '' : ` · ${tr('gerade offline', 'offline right now')}`}${r.canWrite ? ` · <b>${tr('änderbar', 'changeable')}</b>` : ''}<div class="mut">${how}</div>${files}${msgs}</div>`;
}

async function loadConn() {
  try { conn = await (await fetch('/api/connector')).json(); } catch { conn = null; }
  const el = document.getElementById('r-conn'); if (el) el.innerHTML = connHtml();
  if (conn?.enabled && !conn.mcpUrl && !conn.error && !$('rules').hidden) setTimeout(loadConn, 1500);
}

let tts: { readAloud: string; provider: string; voice: string; openaiKey: string; elevenKey: string; openaiVoices: string[]; elevenVoices: [string, string][]; botVoices?: Record<string, string> } | null = null;

function ttsHtml() {
  if (!tts) return `<div class="mut">${tr('Stimmen werden geladen …', 'Loading voices …')}</div>`;
  const p = tts.provider;
  const seg = [['system', tr('System (kostenlos)', 'System (free)')], ['openai', tr('OpenAI (ChatGPT-Stimmen)', 'OpenAI (ChatGPT voices)')], ['elevenlabs', 'ElevenLabs']]
    .map(([k, l]) => `<span class="${p === k ? 'on' : ''}" data-r="tts-prov" data-id="${k}">${l}</span>`).join('');
  let body = '';
  if (p === 'system') {
    body = `<div class="rrow"><select id="r-voice">${germanVoices().map((v) => `<option ${pickVoice()?.name === v.name ? 'selected' : ''}>${esc(v.name)}</option>`).join('') || `<option>${tr('keine deutsche Stimme', 'no matching voice')}</option>`}</select></div>
      <div class="mut">${tr('Mac-Stimmen, lokal und kostenlos – klingen synthetisch.', 'Mac voices, local and free – they sound synthetic.')}</div>`;
  } else if (p === 'openai') {
    body = `<div class="rrow"><select id="r-tvoice">${tts.openaiVoices.map((v) => `<option ${tts!.voice === v ? 'selected' : ''} value="${v}">${v[0].toUpperCase() + v.slice(1)}</option>`).join('')}</select>
      <input id="r-tkey" type="password" autocomplete="off" placeholder="${tts.openaiKey ? `${tr('Schlüssel gespeichert', 'Key saved')} ${esc(tts.openaiKey)}` : tr('OpenAI-API-Schlüssel (sk-…)', 'OpenAI API key (sk-…)')}"></div>
      <div class="mut">${tr('Stimmen wie in ChatGPT (Modell gpt-4o-mini-tts). Abrechnung über dein OpenAI-API-Konto (platform.openai.com), nicht über das ChatGPT-Abo – wenige Cent pro Minute.', 'Voices as in ChatGPT (model gpt-4o-mini-tts). Billed through your OpenAI API account (platform.openai.com), not the ChatGPT subscription – a few cents per minute.')}</div>`;
  } else {
    body = `<div class="rrow"><select id="r-tvoice">${tts.elevenVoices.map(([id, n]) => `<option ${tts!.voice === id ? 'selected' : ''} value="${id}">${n}</option>`).join('')}</select>
      <input id="r-tkey" type="password" autocomplete="off" placeholder="${tts.elevenKey ? `${tr('Schlüssel gespeichert', 'Key saved')} ${esc(tts.elevenKey)}` : tr('ElevenLabs-API-Schlüssel', 'ElevenLabs API key')}"></div>
      <div class="mut">${tr('Deine Stimmen aus ElevenLabs („My Voices“, deutsche zuerst), Modell Eleven v4 – das natürlichste. Neue Stimme: elevenlabs.io → Voices → Explore → Add to my voices, dann hier auswählen.', 'Very natural voices (eleven_multilingual_v2, multilingual). Free monthly quota, then an ElevenLabs subscription. Key under elevenlabs.io → Profile → API Keys.')}</div>`;
  }
  const ra = [['aus', tr('Aus', 'Off')], ['stimme', tr('Nur bei Spracheingabe', 'Only for voice input')], ['immer', tr('Immer', 'Always')]]
    .map(([k, l]) => `<span class="${tts!.readAloud === k ? 'on' : ''}" data-r="tts-read" data-id="${k}">${l}</span>`).join('');
  return `<div class="rlabel">${tr('Vorlesen', 'Read aloud')} <span>${tr('– sollen Bot-Antworten vorgelesen werden?', '– should bot replies be read aloud?')}</span></div>
    <div class="seg rseg">${ra}</div>
    ${tts.readAloud === 'aus' ? '' : `<div class="rlabel" style="margin-top:10px">${tr('Stimme', 'Voice')}</div><div class="seg rseg">${seg}</div>${body}`}
    <div class="rrow"><b class="lnk" data-r="voice-test">${tr('Testen', 'Test')}</b><span class="mut">${tr('Schlüssel bleibt lokal in secrets.json im Datenordner, nie bei den Bots.', 'The key stays local in secrets.json in the data folder, never with the bots.')}</span><span class="sp"></span><button data-r="voice-save">${tr('Speichern', 'Save')}</button></div>`;
}

async function loadTts() {
  try { tts = await (await fetch('/api/tts/settings')).json(); } catch { tts = null; }
  const el = document.getElementById('r-tts');
  if (el) el.innerHTML = ttsHtml();
}

function okBudgetHtml() {
  const s = S();
  const bots = s.nodes.filter((n) => n.isBot);
  const depth = (id: string) => { let d = 0; for (let c = chefOf(id); c; c = chefOf(c)) d++; return d; };
  const r = root(s);
  const order: string[] = [];
  const walk = (id: string) => { if (nodeById(s, id)?.isBot && id !== r) order.push(id); children(s, id).forEach(walk); };
  walk(r);
  const top = bots.filter((b) => b.id !== r && (!chefOf(b.id) || chefOf(b.id) === r)).reduce((a, b) => a + (b.okBudget ?? 0), 0);
  const pool = s.okPool ?? 30;
  return `<div class="rlabel">${tr('OK-Budget', 'OK budget')} <span>${tr('– so viele OKs dürfen Bots pro Tag untereinander geben; jeder Chef verteilt sein Budget weiter. Deine eigenen OKs kosten nichts.', '– this many OKs bots may give each other per day; each boss passes its budget on. Your own OKs cost nothing.')}</span></div>
    <div class="okpool">${tr(`${OWNER()}s Pool pro Tag`, `${OWNER()}'s pool per day`)} <input type="number" min="0" id="r-okpool" value="${pool}"> <span class="mut">${tr('an Haupt-Bots verteilt', 'distributed to main bots')}: ${top}${top > pool ? tr(' – mehr als der Pool!', ' – more than the pool!') : ''} · ${tr('heute genutzt', 'used today')}: ${okUsedToday(r)}</span></div>
    <div class="oklist">${order.map((id) => { const n = nodeById(s, id)!; return `<div style="padding-left:${depth(id) * 14}px"><span class="t">${esc(n.title)}</span><span class="nx">${n.okNext ? `${tr('Bei OK', 'On OK')}: ${esc(n.okNext.text)}` : ''}</span><input type="number" min="0" data-okb="${esc(id)}" value="${n.okBudget ?? 0}" title="${tr('OKs pro Tag, die dieser Bot an seine Unter-Bots geben darf', 'OKs per day this bot may give to its sub-bots')}"><i>${okUsedToday(id)} ${tr('heute', 'today')}</i></div>`; }).join('')}</div>
    <div class="rrow"><span class="sp"></span><button data-r="save-ok">${tr('Speichern', 'Save')}</button></div>`;
}

function renderRules() {
  const s = S();
  $('rules').innerHTML = `<div class="rwrap">
    <div class="rtop"><h2>${tr('Regeln', 'Rules')}</h2><span class="sp"></span><span class="ic" data-r="close" title="${tr('Schließen (Esc)', 'Close (Esc)')}">×</span></div>
    <div class="rsec">
      <div class="rlabel">Vox · ${tr('Bezeichnungen','Vocabulary')}</div>
      <div class="seg rseg"><span class="${voxVocabulary()==='latin'?'on':''}" data-r="vox-vocabulary" data-id="latin">Census · Edictum · Legatio</span><span class="${voxVocabulary()==='public'?'on':''}" data-r="vox-vocabulary" data-id="public">Thinking · Acting · Finding</span></div>
      <div class="mut">${tr('Persönliche lateinische Namen oder öffentliche Produktbegriffe. Unabhängig von der Sprache; nur in diesem Browser.','Personal Latin names or public product labels. Independent of language; this browser only.')}</div>
    </div>
    <div class="rsec">
      <div class="rlabel">${tr('Aktualisieren-Prompt', 'Update prompt')} <span>${tr('– gilt für ↻ an allen Bots', '– applies to ↻ on all bots')}</span></div>
      <textarea id="r-uprompt">${esc(s.updatePrompt ?? defaultUpdatePrompt())}</textarea>
      <div class="rrow"><b class="lnk" data-r="reset">${tr('Standard wiederherstellen', 'Restore default')}</b><span class="sp"></span><button data-r="save-prompt">${tr('Speichern', 'Save')}</button></div>
    </div>
    <div class="rsec">
      <div class="rlabel">${tr('Grundregeln', 'Ground rules')} <span>${tr('– gelten für jeden Bot in jedem Lauf (kurz halten)', '– apply to every bot in every run (keep short)')}</span></div>
      <textarea id="r-global" placeholder="${tr(`z. B. Belege vor Meinung. Keine erfundenen Zahlen. Kosten immer mitdenken. Bei Geld-Entscheidungen ${OWNER()} fragen.`, `e.g. Evidence before opinion. No invented numbers. Always consider costs. Ask ${OWNER()} for money decisions.`)}">${esc(s.globalInstruction ?? '')}</textarea>
      <div class="rrow"><span class="sp"></span><button data-r="save-global">${tr('Speichern', 'Save')}</button></div>
    </div>
    <div class="rsec" id="r-ok">${okBudgetHtml()}</div>
    <div class="rsec"><div class="rlabel">${tr('Papierkorb', 'Trash')} <span>${tr('– entfernte Äste, wiederherstellbar', '– removed branches, restorable')}</span></div>${(s.trash ?? []).slice().reverse().map((t) => `<div class="rrow"><b>${esc(t.title)}</b><span class="mut">${t.nodes.length} ${tr('Knoten', 'nodes')} · ${esc(t.at.slice(0, 16).replace('T', ' '))}</span><span class="sp"></span><b class="lnk" data-r="restore" data-id="${esc(t.id)}">${tr('Wiederherstellen', 'Restore')}</b></div>`).join('') || `<div class="mut">${tr('Leer.', 'Empty.')}</div>`}</div>
    <div class="rsec" id="r-tts">${ttsHtml()}</div>
    <div class="rsec" id="r-hub">${hubHtml()}</div>
    <div class="rsec" id="r-conn">${connHtml()}</div>
    <div class="mut" style="margin-top:18px">${tr('Arbeitsanweisungen einzelner Bereiche bearbeitest du direkt am Bot: ≡ oben im Knotenfenster.', 'You edit the work instructions of individual areas directly on the bot: ≡ at the top of the node window.')}</div>
  </div>`;
}

function openRules(focus?: string) {
  renderRules();
  loadTts();
  loadConn(); loadHub();
  $('rules').hidden = false;
  if (focus) return;
  if (focus) setTimeout(() => {
    const c = document.getElementById(`r-${focus}`);
    c?.scrollIntoView({ block: 'center' });
    c?.classList.add('hl');
    (c?.querySelector('textarea') as HTMLTextAreaElement | null)?.focus();
  }, 30);
}

try { speechSynthesis.onvoiceschanged = () => { if (!$('rules').hidden) renderRules(); }; } catch { /* */ }
$('rules-btn').addEventListener('click', (ev) => { ev.preventDefault(); if ($('rules').hidden) openRules(); else $('rules').hidden = true; });
$('rules').addEventListener('click', async (ev) => {
  const t = (ev.target as HTMLElement).closest('[data-r]') as HTMLElement | null;
  if (!t) return;
  const s = S();
  const id = t.dataset.id ?? '';
  switch (t.dataset.r) {
    case 'close': $('rules').hidden = true; delete $('rules').dataset.mode; break;
    case 'cu-start': { cleanOff.clear(); clean = { ...(clean ?? { nightly: false, preview: null }), running: true }; const w = $('rules').querySelector('.rwrap'); if (w) w.innerHTML = cleanupHtml(); await fetch('/api/cleanup/start', { method: 'POST' }); loadCleanup(); break; }
    case 'owner-web': {
      try {
        await store.saveNow();
        if(store.dirty || store.conflict) throw Error(tr('Speicherkonflikt','Save conflict'));
        const res=await fetch('/api/hub/owner-web',{method:'POST'});
        if(!res.ok) throw Error(tr('Cloud-Anmeldung nicht verfügbar','Cloud sign-in not available'));
        location.assign((await res.json()).url);
      } catch(e) { note(String(e)); }
      break;
    }
    case 'cu-undo': {
      const checkpointId = clean?.undo?.checkpointId;
      if (!checkpointId || !clean?.undo?.available) break;
      if (!confirm(tr('Auf den Stand vor dem Aufräumen zurücksetzen?', 'Restore the state before tidying up?'))) break;
      try {
        await store.saveNow();
        if (store.dirty || store.conflict) throw Error('Pending local edits');
        const response = await fetch('/api/cleanup/undo', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({ checkpointId }) });
        const result = await response.json();
        if (!response.ok || !result.ok) { note(tr('Rücksprung nicht möglich. Änderungen bleiben erhalten.', 'Cannot undo. Existing changes are preserved.')); await loadCleanup(); break; }
        await refresh(true); await loadCleanup();
        note(tr('Stand vor dem Aufräumen wiederhergestellt.', 'State before tidying restored.'));
      } catch { note(tr('Rücksprung konnte nicht bestätigt werden. Bitte Status prüfen.', 'Undo could not be confirmed. Check status.')); await loadCleanup(); }
      break;
    }
    case 'cu-tog': if ((t as HTMLInputElement).checked) cleanOff.delete(id); else cleanOff.add(id); { const w = $('rules').querySelector('.rwrap'); if (w) w.innerHTML = cleanupHtml(); } break;
    case 'cu-all': cleanOff.clear(); { const w = $('rules').querySelector('.rwrap'); if (w) w.innerHTML = cleanupHtml(); } break;
    case 'cu-none': clean?.preview?.items.forEach((x) => cleanOff.add(x.id)); { const w = $('rules').querySelector('.rwrap'); if (w) w.innerHTML = cleanupHtml(); } break;
    case 'cu-nightly': s.cleanupNightly = (t as HTMLInputElement).checked || undefined; store.save(); if (clean) clean.nightly = !!s.cleanupNightly; note(s.cleanupNightly ? tr('Jede Nacht wird eine Vorschau vorbereitet.', 'A preview will be prepared every night.') : tr('Nächtliche Vorschau aus.', 'Nightly preview off.')); break;
    case 'cu-apply': {
      const ids = (clean?.preview?.items ?? []).filter((x) => !cleanOff.has(x.id) && !(clean?.preview?.appliedIds ?? []).includes(x.id)).map((x) => x.id);
      if (!ids.length) { note(tr('Nichts ausgewählt.', 'Nothing selected.')); break; }
      if (!confirm(tr(`${ids.length} Knoten aufräumen? Altes kommt ins Archiv des jeweiligen Knotens.`, `Tidy ${ids.length} nodes? Old content goes into each node's archive.`))) break;
      await store.saveNow();
      const r = await (await fetch('/api/cleanup/apply', { method: 'POST', body: JSON.stringify({ ids }) })).json();
      note(tr(`${r.applied} Knoten aufgeräumt${r.skipped?.length ? ` · übersprungen (inzwischen geändert): ${r.skipped.join(', ')}` : ''}.`, `${r.applied} nodes tidied${r.skipped?.length ? ` · skipped (changed meanwhile): ${r.skipped.join(', ')}` : ''}.`));
      await refresh(true); loadCleanup(); break;
    }
    case 'reset': ($('r-uprompt') as HTMLTextAreaElement).value = defaultUpdatePrompt(); break;
    case 'save-prompt': {
      const v = ($('r-uprompt') as HTMLTextAreaElement).value.trim();
      s.updatePrompt = v && v !== defaultUpdatePrompt() ? v : undefined;
      store.save(); note(tr('Aktualisieren-Prompt gespeichert – gilt für alle Bots.', 'Update prompt saved – applies to all bots.')); break;
    }
    case 'conn': {
      if (id === 'on' && !confirm(tr('Mind über einen Cloudflare-Tunnel aus dem Internet erreichbar machen? Erreichbar ist nur der Connector mit geheimem Schlüssel.', 'Make Mind reachable from the internet via a Cloudflare tunnel? Only the connector with a secret key is reachable.'))) break;
      conn = await (await fetch('/api/connector', { method: 'PUT', body: JSON.stringify({ enabled: id === 'on' }) })).json();
      const el = document.getElementById('r-conn'); if (el) el.innerHTML = connHtml();
      if (id === 'on') setTimeout(loadConn, 1500);
      break;
    }
    case 'conn-restart': { conn = await (await fetch('/api/connector', { method: 'PUT', body: JSON.stringify({ restart: true }) })).json(); const el = document.getElementById('r-conn'); if (el) el.innerHTML = connHtml(); note(tr('Tunnel startet neu – neue Adresse in ein paar Sekunden.', 'Tunnel restarting – new address in a few seconds.')); setTimeout(loadConn, 4000); break; }
    case 'hub-connect': {
      const txt = await dgText({ cmd: 'connect', args: [], as: OWNER_ID, mandate: OWNER_ID });
      const m = txt.match(/https?:\/\/\S+#\S+/); hubLink = m ? m[0] : '';
      if (m) copy(m[0], tr('Link kopiert – an die andere Person schicken.', 'Link copied – send it to the other person.')); else note(txt.trim());
      const el = document.getElementById('r-hub'); if (el) el.innerHTML = hubHtml(); break;
    }
    case 'hub-copy': copy(($('r-hub-mcp') as HTMLInputElement).value, tr('Connector-Adresse kopiert.', 'Connector address copied.')); break;
    case 'hub-save': case 'hub-join': {
      const body = t.dataset.r === 'hub-save'
        ? { cmd: 'hub', args: [($('r-hub-url') as HTMLInputElement).value.trim(), ($('r-hub-key') as HTMLInputElement).value.trim()].filter(Boolean) }
        : { cmd: 'join', args: [($('r-join') as HTMLInputElement).value.trim()] };
      if (!body.args[0]) { note(tr('Erst ausfüllen.', 'Fill it in first.')); break; }
      note((await dgText({ ...body, as: OWNER_ID, mandate: OWNER_ID })).trim());
      await loadHub(); await refresh(true); break;
    }
    case 'conn-fixed': case 'conn-unfix': {
      const body = t.dataset.r === 'conn-unfix' ? { cfToken: '', cfHost: '' } : { cfToken: ($('r-cftoken') as HTMLInputElement).value.trim(), cfHost: ($('r-cfhost') as HTMLInputElement).value.trim() };
      if (t.dataset.r === 'conn-fixed' && (!body.cfToken || !body.cfHost)) { note(tr('Hostname und Token eintragen.', 'Enter hostname and token.')); break; }
      conn = await (await fetch('/api/connector', { method: 'PUT', body: JSON.stringify(body) })).json(); setTimeout(loadConn, 3000); note(t.dataset.r === 'conn-fixed' ? tr('Feste Adresse gespeichert – Tunnel startet neu.', 'Fixed address saved – tunnel restarting.') : tr('Zurück zum Schnelltunnel.', 'Back to the quick tunnel.')); break;
    }
    case 'conn-copy': { copy(($('r-mcp') as HTMLInputElement).value, tr('Connector-Adresse kopiert.', 'Connector address copied.')); break; }
    case 'conn-rotate': {
      if (!confirm(tr('Neuen Schlüssel erzeugen? Die bisherige Connector-Adresse funktioniert dann nicht mehr.', 'Generate a new key? The current connector address will then stop working.'))) break;
      conn = await (await fetch('/api/connector', { method: 'PUT', body: JSON.stringify({ rotate: true }) })).json();
      const el = document.getElementById('r-conn'); if (el) el.innerHTML = connHtml();
      note(tr('Neuer Schlüssel – Adresse im Connector ersetzen.', 'New key – replace the address in the connector.')); break;
    }
    case 'vox-vocabulary': { setVoxVocabulary(id==='public'?'public':'latin'); renderRules(); break; }
    case 'tts-read': {
      tts = await (await fetch('/api/tts/settings', { method: 'PUT', body: JSON.stringify({ readAloud: id }) })).json();
      const el = document.getElementById('r-tts'); if (el) el.innerHTML = ttsHtml();
      note(id === 'aus' ? tr('Vorlesen ausgeschaltet.', 'Read-aloud switched off.') : id === 'immer' ? tr('Alle Bot-Antworten an dich werden vorgelesen.', 'All bot replies to you will be read aloud.') : tr('Antworten auf Spracheingaben werden vorgelesen.', 'Replies to voice input will be read aloud.'));
      break;
    }
    case 'tts-prov': {
      if (tts) tts.provider = id;
      const el = document.getElementById('r-tts'); if (el) el.innerHTML = ttsHtml();
      break;
    }
    case 'voice-save':
    case 'voice-test': {
      if (!tts) break;
      const body: Record<string, string> = { provider: tts.provider };
      if (tts.provider === 'system') {
        try { localStorage.setItem(VOICE_KEY, ($('r-voice') as HTMLSelectElement).value); } catch { /* */ }
      } else {
        body.voice = ($('r-tvoice') as HTMLSelectElement).value;
        const k = ($('r-tkey') as HTMLInputElement).value.trim();
        if (k) body[tts.provider === 'openai' ? 'openaiKey' : 'elevenKey'] = k;
      }
      tts = await (await fetch('/api/tts/settings', { method: 'PUT', body: JSON.stringify(body) })).json();
      const el = document.getElementById('r-tts'); if (el) el.innerHTML = ttsHtml();
      if (t.dataset.r === 'voice-test') speak(tr(`Hallo ${OWNER()}. So klinge ich, wenn ich dir die Antworten deiner Bots vorlese. Klingt das gut?`, `Hello ${OWNER()}. This is how I sound when I read your bots' answers to you. Does that sound good?`));
      else note(tr('Vorlesestimme gespeichert.', 'Read-aloud voice saved.'));
      break;
    }
    case 'save-ok': {
      const v = Math.max(0, Math.floor(Number(($('r-okpool') as HTMLInputElement).value) || 0));
      s.okPool = v;
      $('rules').querySelectorAll<HTMLInputElement>('input[data-okb]').forEach((i) => { const n = nodeById(s, i.dataset.okb!); if (n) { const b = Math.max(0, Math.floor(Number(i.value) || 0)); if (b) n.okBudget = b; else delete n.okBudget; } });
      store.save(); note(tr('OK-Budget gespeichert.', 'OK budget saved.')); const el = document.getElementById('r-ok'); if (el) el.innerHTML = okBudgetHtml(); break;
    }
    case 'restore': { if (restoreBranch(s, t.dataset.id!)) { store.save(); draw(); renderRules(); note(tr('Ast wiederhergestellt.', 'Branch restored.')); } break; }
    case 'save-global': {
      s.globalInstruction = ($('r-global') as HTMLTextAreaElement).value.trim() || undefined;
      store.save(); note(tr('Grundregeln gespeichert – gelten ab dem nächsten Lauf für alle Bots.', 'Ground rules saved – apply to all bots from the next run.')); break;
    }
    case 'save': {
      const v = ($('rules').querySelector(`textarea[data-instr="${CSS.escape(id)}"]`) as HTMLTextAreaElement).value.trim();
      nodeById(s, id)!.instruction = v ? { text: v, at: new Date().toISOString(), by: OWNER_ID } : undefined;
      touch(s, id, 'bearbeitung', tr(`Arbeitsanweisung von ${OWNER()} bearbeitet.`, `Work instruction edited by ${OWNER()}.`));
      store.save(); note(tr(`Arbeitsanweisung von ${nodeById(s, id)?.title} gespeichert.`, `Work instruction of ${nodeById(s, id)?.title} saved.`)); renderRules(); openRules(id); break;
    }
    case 'update': {
      await store.saveNow();
      const r = await fetch('/api/bot/update', { method: 'POST', body: JSON.stringify({ nodeId: id }) }).catch(() => null);
      note(r?.ok ? tr(`${nodeById(s, id)?.title} aktualisiert sich.`, `${nodeById(s, id)?.title} is updating itself.`) : tr('Aktualisieren konnte nicht gestartet werden.', 'Update could not be started.')); break;
    }
    case 'show': {
      $('rules').hidden = true;
      ancestors(s, id).forEach((x) => collapsed.delete(x));
      saveFold();
      sel = { kind: 'node', id };
      draw();
      break;
    }
  }
});

// ───────── Voice input ─────────

type Rec = { lang: string; interimResults: boolean; continuous: boolean; start(): void; stop(): void; onresult: (e: { results: ArrayLike<ArrayLike<{ transcript: string }> & { isFinal: boolean }> }) => void; onend: () => void; onerror: (e: { error: string }) => void };
let rec: Rec | null = null;
let spoken = false;

const getInp = () => document.getElementById('prompt') as HTMLInputElement | null;

function setRecUi(on: boolean, text = '') {
  document.getElementById('mic')?.classList.toggle('rec', on);
  const lb = document.getElementById('livebar');
  if (!lb) return;
  lb.hidden = !on;
  lb.innerHTML = on ? `<i class="dot"></i> ${text ? `${tr('hört zu', 'listening')}: <b>${esc(text.slice(-140))}</b>` : tr('Aufnahme läuft – sprich jetzt. 🎤 beendet, ↑ sendet.', 'Recording – speak now. 🎤 stops, ↑ sends.')}` : '';
}

function toggleMic() {
  if (rec) { rec.stop(); return; }
  const Ctor = (window as unknown as { SpeechRecognition?: new () => Rec; webkitSpeechRecognition?: new () => Rec }).SpeechRecognition
    ?? (window as unknown as { webkitSpeechRecognition?: new () => Rec }).webkitSpeechRecognition;
  if (!Ctor || !getInp()) { note(tr('Spracheingabe wird von diesem Browser nicht unterstützt – bitte in Chrome oder Safari öffnen.', 'Voice input is not supported by this browser – please open in Chrome or Safari.')); return; }
  rec = new Ctor();
  rec.lang = LOC();
  rec.interimResults = true;
  rec.continuous = true;
  const base = getInp()!.value ? getInp()!.value + ' ' : '';
  const inputKey=$('pop').dataset.key;
  rec.onresult = (e) => {
    if($('pop').dataset.key!==inputKey||$('pop').hidden)return;
    let fin = '', interim = '';
    for (let i = 0; i < e.results.length; i++) {
      const r = e.results[i] as ArrayLike<{ transcript: string }> & { isFinal: boolean };
      if (r.isFinal) fin += r[0].transcript; else interim += r[0].transcript;
    }
    const inp = getInp();
    if (inp) { inp.value = base + fin + interim; inp.scrollLeft = inp.scrollWidth; }
    setRecUi(true, fin + interim);
    spoken = true;
  };
  rec.onerror = (e) => { note(e.error === 'not-allowed' ? tr('Mikrofon nicht erlaubt – im Browser freigeben (im Claude-Fenster ist es gesperrt, bitte Chrome/Safari).', 'Microphone not allowed – grant it in the browser (it is blocked in the Claude window, please use Chrome/Safari).') : `${tr('Spracheingabe', 'Voice input')}: ${e.error}`); };
  rec.onend = () => { rec = null; setRecUi(false); if($('pop').dataset.key===inputKey)getInp()?.focus(); };
  rec.start();
  setRecUi(true);
}

// Global query dock. Independent from the selected contact and contact notes.
let globalRec:Rec|null=null,globalThread:string|null=null,globalRun:string|null=null,globalVoice=false,globalPreview='',globalQuestion='';
function installGlobalDock(){
  const dock=document.createElement('section');dock.id='global-dock';
  dock.innerHTML='<div id="global-answer" hidden><div class="global-answer-head"><b>Mind</b><button id="global-answer-close" aria-label="'+tr('Antwort schließen','Close answer')+'">×</button></div><div id="global-answer-body"></div></div><form id="global-form" autocomplete="off"><div class="global-input-shell"><input id="global-prompt" aria-label="'+tr('Frage an ganz Mind','Question to all of Mind')+'" placeholder="'+tr('Frag Mind …','Ask Mind …')+'"><button id="global-submit" type="submit" aria-label="'+tr('Senden','Send')+'">↑</button></div><button id="global-mode" type="button" title="'+tr('Spracheingabe','Voice input')+'" aria-label="'+tr('Spracheingabe','Voice input')+'"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"><rect x="9" y="3" width="6" height="12" rx="3"/><path d="M5 11v1a7 7 0 0 0 14 0v-1M12 19v3M9 22h6"/></svg></button></form><div id="global-transcript" hidden></div>';
  document.body.appendChild(dock);
  const input=$('global-prompt') as HTMLInputElement,form=$('global-form'),mode=$('global-mode') as HTMLButtonElement;
  const stop=()=>{globalVoice=false;dock.classList.remove('voice');mode.title=tr('Spracheingabe','Voice input');mode.setAttribute('aria-label',tr('Spracheingabe','Voice input'));$('global-transcript').hidden=true;input.focus();};
  mode.addEventListener('click',()=>{
    if(globalVoice){if(globalRec)globalRec.stop();stop();return;}
    const Ctor=(window as unknown as {SpeechRecognition?:new()=>Rec;webkitSpeechRecognition?:new()=>Rec}).SpeechRecognition??(window as unknown as {webkitSpeechRecognition?:new()=>Rec}).webkitSpeechRecognition;
    if(!Ctor){note(tr('Spracheingabe in diesem Browser nicht verfügbar.','Voice input is not available in this browser.'));return;}
    if(rec)rec.stop();
    const r=new Ctor();globalRec=r;globalVoice=true;dock.classList.add('voice');mode.title=tr('Aufnahme beenden','Stop recording');mode.setAttribute('aria-label',tr('Aufnahme beenden','Stop recording'));
    $('global-transcript').hidden=false;$('global-transcript').textContent=tr('Sprich jetzt …','Speak now …');
    r.lang=LOC();r.continuous=true;r.interimResults=true;
    const base=input.value.trim()?input.value.trim()+' ':'';
    r.onresult=e=>{if(globalRec!==r)return;let txt='';for(let i=0;i<e.results.length;i++)txt+=e.results[i][0].transcript;input.value=base+txt;$('global-transcript').textContent=input.value;};
    r.onerror=e=>{note(tr('Spracheingabe: ','Voice input: ')+e.error);};
    r.onend=()=>{if(globalRec===r){globalRec=null;stop();}};
    try{r.start();}catch{globalRec=null;stop();note(tr('Mikrofon konnte nicht gestartet werden.','Could not start the microphone.'));}
  });
  form.addEventListener('submit',e=>{e.preventDefault();if(globalVoice)return;void submitGlobalQuery(input);});
  $('global-answer-close').addEventListener('click',()=>{$('global-answer').hidden=true;});
}
async function submitGlobalQuery(input:HTMLInputElement){
  const question=input.value.trim();if(!question)return;
  if(globalRun&&liveRuns.some(r=>r.id===globalRun&&r.status==='läuft')){note(tr('Die vorherige Frage läuft noch.','The previous question is still running.'));return;}
  globalQuestion=question;globalThread='global-'+crypto.randomUUID();globalRun=null;globalPreview='';
  const s=S(),owner=root(s),contacts=people(s);
  const subject=contacts.filter(n=>question.toLowerCase().includes(n.title.toLowerCase())).sort((a,b)=>b.title.length-a.title.length)[0];
  const from=subject?.id??owner;
  const query=subject?question.slice(0,question.toLowerCase().indexOf(subject.title.toLowerCase()))+' '+question.slice(question.toLowerCase().indexOf(subject.title.toLowerCase())+subject.title.length):question;
  const matches=requestMatches(s,from,query).filter(m=>m.id!==owner);
  const preview=document.createElement('div');
  for(const m of matches.slice(0,4)){
    const btn=document.createElement('button');btn.className='global-route';btn.textContent=m.title+' · '+(m.paths[0]?m.paths[0].map(id=>nodeById(s,id)?.title??id).join(' → '):tr('Kein bestätigter Weg','No confirmed path'))+' · '+m.matchedLabels.join(', ');
    btn.addEventListener('click',()=>{if(!m.paths.length){note(tr('Kein bestätigter Weg','No confirmed path'));return;}if(!netPlane()){plane=2;}setFocus(m.id,{from,to:m.id,text:query});});
    preview.appendChild(btn);
  }
  globalPreview=matches.length?tr('Lokale Treffer (Schlüsselwörter, keine KI-Bewertung):','Local matches (keywords, no AI rating):'):tr('Keine eindeutigen lokalen Treffer.','No clear local matches.');
  const box=$('global-answer');box.hidden=false;const body=$('global-answer-body');body.replaceChildren();
  const text=document.createElement('p');text.textContent=globalPreview;body.append(text,preview);
  const answer=document.createElement('div');answer.id='global-ai-answer';answer.textContent=tr('Frage an den Hauptbot …','Asking the main bot …');body.append(answer);
  try{
    await store.saveNow();if(store.conflict)throw Error(tr('Speicherkonflikt','Save conflict'));
    const hints=matches.slice(0,8).map(m=>m.title+' | '+m.matchedLabels.join(', ')+' | '+(m.paths[0]?.map(id=>nodeById(s,id)?.title??id).join(' → ')??tr('kein bestätigter Weg','no confirmed path'))).join('\n');
    const r=await fetch('/api/bot/run',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({nodeId:owner,threadId:globalThread,via:'text',text:tr('Globale Frage an MIND, nur beantworten, keine Daten verändern oder Kontakte anschreiben. Verwende belegte Daten und kennzeichne Unsicherheit. Bei Netzwerkfragen nenne den Weg und warum.\nFrage: ','Global question to MIND – only answer, do not change any data or contact anyone. Use documented data and mark uncertainty. For network questions, name the path and why.\nQuestion: ')+question+tr('\nLokale Suchkandidaten (nicht verifiziert):\n','\nLocal search candidates (not verified):\n')+hints})});
    if(!r.ok)throw Error(await r.text());
    const run=await r.json();globalRun=run.id;liveRuns.push(run);input.value='';renderGlobalAnswer();
  }catch(e){answer.textContent=tr('Hauptbot nicht erreichbar: ','Main bot not reachable: ')+String(e);}
}
function renderGlobalAnswer(){
  if(!globalThread)return;const answer=document.getElementById('global-ai-answer');if(!answer)return;
  const message=S().botMessages.filter(m=>m.threadId===globalThread&&(m.kind==='antwort'||m.kind==='fehler')).at(-1);
  const run=liveRuns.find(r=>r.id===globalRun);
  if(message){answer.textContent=message.text;answer.classList.remove('pending');}
  else if(run?.status==='fehlgeschlagen'){answer.textContent=tr('Hauptbot-Lauf fehlgeschlagen. Lokale Treffer bleiben verfügbar.','Main bot run failed. Local matches remain available.');}
  else if(run){answer.textContent=(run.model||run.runtime)+' · '+(run.status==='fertig'?tr('Antwort wird geladen …','Loading answer …'):tr('arbeitet …','working …'));}
}

async function sendInput() {
  const inp = getInp();
  if (!inp || !inp.value.trim()) return;
  const v = inp.value;
  if(rec){rec.onresult=()=>{};rec.stop();}
  if(sel?.kind==='node'&&showsProfile(sel.id)){
    const id=sel.id;
    try{
      saveObservation(S(),id,'',v.trim(),[],'','');
      store.dirty=true;await store.saveNow();
      if(store.conflict||store.offline||store.dirty){note(tr('Notiz nicht bestätigt – Eingabe bleibt erhalten.','Note not confirmed – your input is kept.'));return;}
      if($('pop').dataset.key==='node:'+id){const field=getInp();if(field&&field.value===v)field.value='';renderPop();}
      note(tr('Notiz gespeichert. Lokale KI wertet sie aus.','Note saved. Local AI is evaluating it.'));
      const obs=nodeById(S(),id)?.connectionObservations?.find(o=>o.text===v.trim());
      if(obs&&!reviewFor(noteKey(id,obs.at)))void analyzeContactNote(id,obs.at);
    }catch(e){note(String(e));}
    spoken=false;return;
  }
  inp.value = '';
  send(v, spoken ? 'stimme' : 'text');
  spoken = false;
}

// ───────── Interaction ─────────

let lastMapClick:{key:string;at:number;x:number;y:number}|null=null;
let lastFocusClick=0;
let networkClickTimer:number|undefined;
function selectNetworkPerson(id:string,fullPath:boolean){
  if(!connectionsView()||id===root(S())||!pos.has(id))return;
  menuOpen=false;childInput=false;modelMenu=false;nodeMenu=null;replyKey=null;detailsOpen=false;minimized=false;ownerChat=false;
  if(fullPath){
    const routes=shortestContactRoutes(S(),root(S()),id);
    const path=routes.find(p=>p.every(k=>pos.has(k)));
    satelliteTrail=path?path.slice(1):[id];
    satellitePlans=[];satellitePoints.clear();satelliteMoving=false;
    if(!path)note(tr('Kein dokumentierter Verbindungspfad vorhanden.','No documented connection path.'));
    orbitPlaying=true;
  }
  sel={kind:'node',id};
  draw();followOrbitNode(id);orbitButton();ensureOrbitFrame();
}
svg.addEventListener('dblclick',(ev)=>{
  ev.preventDefault();
  if(connectionsView()){
    const id=networkHit(ev.clientX,ev.clientY,ev.target as Element);
    if(id&&id!==root(S())&&performance.now()-lastFocusClick>350){
      window.clearTimeout(networkClickTimer);lastMapClick=null;lastFocusClick=performance.now();selectNetworkPerson(id,true);
    }
    return;
  }
  if(!(ev.target as Element).closest('[data-node],[data-edge]')&&focusId&&performance.now()-lastFocusClick>600)setFocus(null);
});

svg.addEventListener('click', async (ev) => {
  const t = ev.target as Element;
  if (dragged) return;
  const act = t.closest('[data-act]');
  if (act) { doAct(act.getAttribute('data-act')!, sel?.kind === 'node' ? sel.id : root(S())); return; }
  const fd = t.closest('[data-fold]');
  if (fd) {
    const id = fd.getAttribute('data-fold')!;
    if (collapsed.has(id)) collapsed.delete(id); else collapsed.add(id);
    saveFold();
    draw();
    return;
  }
  const nodeEl = t.closest('[data-node]');
  const nid = nodeEl?.getAttribute('data-node');
  if(connectionsView()){
    const id=networkHit(ev.clientX,ev.clientY,t);
    if(id&&id!==root(S())){
      const now=performance.now(),key='node:'+id;
      if(lastMapClick?.key===key&&now-lastMapClick.at<500&&Math.hypot(ev.clientX-lastMapClick.x,ev.clientY-lastMapClick.y)<15){
        window.clearTimeout(networkClickTimer);lastMapClick=null;lastFocusClick=now;selectNetworkPerson(id,true);return;
      }
      window.clearTimeout(networkClickTimer);lastMapClick={key,at:now,x:ev.clientX,y:ev.clientY};
      // Let a real double-click arrive before moving the camera on a single click.
      if(ev.detail>0)networkClickTimer=window.setTimeout(()=>{lastMapClick=null;selectNetworkPerson(id,false);},300);
      else selectNetworkPerson(id,false);
      return;
    }
    window.clearTimeout(networkClickTimer);lastMapClick=null;
  }
  if (nid && sel?.kind === 'node' && sel.id === nid && minimized) { minimized = false; renderPop(); return; }
  minimized = false;
  const edgeEl = t.closest('[data-edge]');
  const clickedEdge=edgeEl?.getAttribute('data-edge');
  const key=nid?'node:'+nid:clickedEdge?'edge:'+clickedEdge:'';
  const now=performance.now();
  if(key&&lastMapClick?.key===key&&now-lastMapClick.at<500&&Math.hypot(ev.clientX-lastMapClick.x,ev.clientY-lastMapClick.y)<12){
    lastMapClick=null;lastFocusClick=now;
    const target=nid??S().edges.find(e=>e.id===clickedEdge)?.to;
    if(target)setFocus(target===focusId?null:target);
    return;
  }
  lastMapClick=key?{key,at:now,x:ev.clientX,y:ev.clientY}:null;
  menuOpen = false;
  childInput = false;
  modelMenu = false;
  nodeMenu = null;
  replyKey = null;
  detailsOpen = false;
  if (nodeEl && nodeEl.getAttribute('data-node') === root(S()) && !ownerChat) {
    // click on the owner: cockpit (the owner's centre); action buttons above the owner stay visible
    sel = { kind: 'node', id: root(S()) };
    draw(); $('pop').hidden = true; openCockpit(); return;
  }
  ownerChat = false;
  if (nodeEl) sel = { kind: 'node', id: nodeEl.getAttribute('data-node')! };
  else if (edgeEl) {
    const e=S().edges.find(x=>x.id===edgeEl.getAttribute('data-edge'));
    const current=satelliteTrail.at(-1);
    if(connectionsView()&&e&&current&&(e.from===current||e.to===current)){const id=e.from===current?e.to:e.from;sel={kind:'node',id};}
    else sel = { kind: 'edge', id: edgeEl.getAttribute('data-edge')! };
  }
  else sel = null;
  draw();
  if(connectionsView()&&sel?.kind==='node')followOrbitNode(sel.id);else orbitFollow=null;
});

/** Rename a mirrored node: the change travels to the owner's Mind and comes back with the next snapshot. */
async function renameRemote(id: string, title: string) {
  const n = nodeById(S(), id); const r = n?.remote;
  if (!r) return;
  if (!r.canWrite) { note(tr(`Nur lesen – „${esc(n!.title)}“ gehört zum Mind von ${esc(r.origin)}. Frage den Bot dort unten im Fenster.`, `Read only – "${esc(n!.title)}" belongs to ${esc(r.origin)}'s Mind. Ask the bot there in the box below.`)); return; }
  try {
    const res = await (await fetch('/api/hub/write', { method: 'POST', body: JSON.stringify({ nodeId: id, cmd: 'set-title', args: [title] }) })).json();
    if (res.error) { note(res.error); return; }
    note(res.online
      ? tr(`An ${esc(r.origin)} geschickt – erscheint nach dem nächsten Abgleich.`, `Sent to ${esc(r.origin)} – appears after the next sync.`)
      : tr(`Vorgemerkt – ${esc(r.origin)}s Mind ist offline, die Änderung wird übernommen, sobald es wieder läuft.`, `Queued – ${esc(r.origin)}'s Mind is offline, the change will be applied once it runs again.`));
  } catch (e) { note(String((e as Error).message ?? e)); }
}

// Double-click on the name in the window: rename (Enter saves, Esc cancels)
$('pop').addEventListener('dblclick', (ev) => {
  const el = (ev.target as HTMLElement).closest('[data-rename]') as HTMLElement | null;
  if (!el || el.querySelector('input')) return;
  const id = el.dataset.rename!;
  const n = nodeById(S(), id);
  if (!n) return;
  ev.preventDefault();
  const inp = document.createElement('input');
  inp.className = 'rename'; inp.value = n.title;
  el.textContent = ''; el.appendChild(inp); inp.focus(); inp.select();
  let done = false;
  const finish = (save: boolean) => {
    if (done) return; done = true;
    const v = inp.value.trim();
    inp.blur(); // window may redraw again
    if (save && v && v !== n.title) {
      // Gespiegelter Knoten: lokal zu schreiben wäre sinnlos, der nächste Abgleich baut die Spiegelung neu auf.
      // Mit Schreibrecht geht die Umbenennung als Post an den Eigentümer, ohne Recht sagen wir, dass es nicht geht.
      if (n.remote) { void renameRemote(id, v); renderPop(); return; }
      const old = n.title; n.title = v; touch(S(), id, 'bearbeitung', tr(`Umbenannt: „${old}“ → „${v}“.`, `Renamed: "${old}" → "${v}".`)); commit(); note(tr(`Umbenannt in „${v}“.`, `Renamed to "${v}".`));
    }
    else renderPop();
  };
  inp.addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); finish(true); } if (e.key === 'Escape') { e.preventDefault(); e.stopPropagation(); finish(false); } });
  inp.addEventListener('blur', () => finish(true));
});

$('pop').addEventListener('change',async ev=>{
 const t=ev.target as HTMLSelectElement;
 if(t.matches('select[data-botvoice]')){
   const id=t.dataset.botvoice!;
   try{const r=await fetch('/api/tts/settings',{method:'PUT',body:JSON.stringify({botVoices:{[id]:t.value}})});if(!r.ok)throw Error();tts=await r.json();
     if((tts?.botVoices?.[id]??'')!==t.value)throw Error();
     note(t.value?tr(`Stimme für „${nodeById(S(),id)?.title}“ gespeichert.`,`Voice saved for "${nodeById(S(),id)?.title}".`):tr('Wieder Standardstimme.','Back to the default voice.'));
   }catch{note(tr('Stimme konnte nicht gespeichert werden – Mind-Server neu starten?','Voice could not be saved – restart the Mind server?'));}
   return;
 }
 if(!t.matches('select[data-note-choice]')||sel?.kind!=='node')return;
 const key=noteKey(sel.id,t.dataset.noteAt??''),r=reviewFor(key);if(!r)return;
 (r.choices??={})[t.dataset.noteChoice!]=t.value;setReview(key,r);
});
$('pop').addEventListener('click', async (ev) => {
  const t = ev.target as HTMLElement;
  if (t.closest('.botvoice')) {
    const vt = t.closest('[data-voicetest]');
    if (vt) { const id = vt.getAttribute('data-voicetest')!; speak(tr(`Hallo ${OWNER()}, ich bin ${nodeById(S(), id)?.title}. So klinge ich.`, `Hello ${OWNER()}, I am ${nodeById(S(), id)?.title}. This is how I sound.`), id, (vt.parentElement!.querySelector('select') as HTMLSelectElement).value || undefined); }
    return;
  }
  const s = S();
  const a = t.closest('[data-a]')?.getAttribute('data-a');
  if(['note-analyze','note-approve-topics','note-approve-relation'].includes(a??'')&&sel?.kind==='node'){
    const id=sel.id,n=nodeById(s,id),button=t.closest<HTMLElement>('[data-note-at]'),at=button?.dataset.noteAt??'',obs=n?.connectionObservations?.find(o=>o.at===at);
    if(!n||n.remote||!obs)return;
    if(a==='note-analyze'){void analyzeContactNote(id,at);return;}
    const key=noteKey(id,at),r=reviewFor(key);if(!r?.result||r.status!=='ready')return;
    const i=Number(button?.dataset.noteIndex),rel=r.result.relations[i];
    let other='',relation='',labels:string[]=[];
    if(a==='note-approve-topics'){if(r.topicsApplied)return;labels=r.result.topics;}
    else{
      if(!rel||r.applied?.includes(i))return;
      const select=button?.parentElement?.querySelector<HTMLSelectElement>('select');
      other=select?.value??'';relation=rel.relation;
      const target=localPeople(s).find(p=>p.id===other&&p.id!==id);
      if(!target){note(tr('Bitte einen Kontakt auswählen.','Select a contact first.'));return;}
      if(!confirm(tr('Verbindung bestätigen: ','Confirm connection: ')+n.title+' · '+relation+' · '+target.title))return;
    }
    try{
      saveObservation(s,id,'',obs.text,labels,other,relation);store.dirty=true;await store.saveNow();
      if(store.conflict||store.offline||store.dirty)throw Error('Save not confirmed');
      if(a==='note-approve-topics')r.topicsApplied=true;else(r.applied??=[]).push(i);
      setReview(key,r);draw();note(tr('Bestätigte Angaben gespeichert.','Confirmed details saved.'));
    }catch(e){note(String(e));}
    return;
  }
  if(sel?.kind==='node'&&['skill-save','activity-add'].includes(a??'')){
    const n=nodeById(s,sel.id);if(!n||!contactIds.has(n.id))return;
    if(a==='skill-save'){
      const sector=(document.getElementById('person-sector') as HTMLSelectElement).value;
      const label=(document.getElementById('person-primary-skill') as HTMLInputElement).value.trim().slice(0,160);
      if(!skillSectors.includes(sector))return;n.connectionSector=sector;n.connectionPrimarySkill=label||undefined;n.connectionSectorProvisional=false;
    }else{
      const kind=(document.getElementById('person-activity-kind') as HTMLSelectElement).value as NonNullable<GraphNode['connectionActivity']>[number]['kind'];
      if(!['email','call','meeting','message','mention','research','reported'].includes(kind))return;
      (n.connectionActivity??=[]).push({kind,at:new Date().toISOString()});
    }
    commit();return;
  }
  if(sel?.kind==='node'&&['request-add','request-activate','request-route'].includes(a??'')){
    const n=nodeById(s,sel.id)!;
    if(a==='request-add'){
      const input=document.getElementById('person-request-input') as HTMLInputElement;
      const text=input?.value.trim();if(!text)return;
      (n.connectionRequests??=[]).push({id:'req-'+crypto.randomUUID(),text,at:new Date().toISOString(),simulation:true});
      input.value='';requestResults=null;commit();return;
    }
    if(a==='request-activate'){
      const q=n.connectionRequests?.find(q=>q.id===t.closest('[data-request]')?.getAttribute('data-request'));
      if(!q)return;const matches=requestMatches(s,n.id,q.text);requestResults={personId:n.id,requestId:q.id,matches};renderPop();
      const best=matches[0];if(best?.paths.length){setFocus(best.id,{from:n.id,to:best.id,text:q.text});note(best.paths.length+tr(' kürzeste Wege · ',' shortest paths · ')+(best.paths[0].length-1)+tr(' Verbindungen',' connections'));}
      return;
    }
    const target=t.closest('[data-target]')?.getAttribute('data-target');
    const q=n.connectionRequests?.find(q=>q.id===requestResults?.requestId);
    if(target&&q){if(shortestContactRoutes(s,n.id,target).length)setFocus(target,{from:n.id,to:target,text:q.text});else note(tr('Kein bestätigter Weg','No confirmed path'));}return;
  }
  if(a==='person-neighbour'){
    const id=t.closest('[data-person]')?.getAttribute('data-person');if(!id||id===root(s))return;
    if(focusId)setFocus(null);sel={kind:'node',id};draw();followOrbitNode(id);return;
  }
  if(a==='focus-path'&&sel){const id=sel.kind==='node'?sel.id:S().edges.find(e=>e.id===sel!.id)?.to;if(id)setFocus(focusId===id?null:id);return;}
  const preset = t.closest('[data-preset]')?.getAttribute('data-preset');
  const del = t.getAttribute('data-del');
  const run = t.getAttribute('data-run');
  if (del) { removePrompt(s, del); return commit(); }
  const eff = t.getAttribute('data-effort'), acc = null as string | null, cancel = t.getAttribute('data-cancel');
  if (cancel) { await fetch('/api/bot/cancel', { method: 'POST', body: JSON.stringify({ runId: cancel }) }); note(tr('Lauf wird abgebrochen …', 'Cancelling run …')); return refresh(true); }
  if ((eff || acc) && sel?.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' }), ...(eff ? { effort: eff as never } : {}), ...(acc ? { access: acc as never } : {}) };
    touch(s, n.id, 'bot', eff ? tr(`Denkstufe: ${eff}.`, `Reasoning level: ${eff}.`) : tr(`Zugriff: ${acc}.`, `Access: ${acc}.`));
    return commit(false);
  }
  const sourceConnector = t.closest('[data-source-connector]')?.getAttribute('data-source-connector') as SourceConnector | null;
  const sourceId = t.closest('[data-source-id]')?.getAttribute('data-source-id');
  const sourceAll = t.closest('[data-source-all]')?.getAttribute('data-source-all');
  if (sel?.kind === 'node' && (sourceConnector || sourceId || sourceAll != null)) {
    const n = nodeById(s, sel.id)!;
    const p = n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' };
    if (sourceConnector && SOURCE_CONNECTORS.includes(sourceConnector)) {
      const current = sourceConnectors(p);
      n.agentProfile = { ...p, sourceConnectors: current.includes(sourceConnector) ? current.filter(k => k !== sourceConnector) : [...current, sourceConnector], session: null };
    } else {
      const all = p.sourceMode !== 'selected' && !p.allowedSourceIds.length;
      const current = all ? [...n.sourceIds] : [...p.allowedSourceIds];
      const selected = sourceId ? (current.includes(sourceId) ? current.filter(k => k !== sourceId) : [...current, sourceId]) : [];
      n.agentProfile = { ...p, sourceMode: sourceAll === '1' ? 'all' : 'selected', allowedSourceIds: selected, session: null };
    }
    touch(s, n.id, 'bot', tr('Quellenauswahl geändert.', 'Source selection changed.'));
    return commit(false);
  }
  const mail = t.getAttribute('data-mail');
  if (mail && sel?.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    if (mail === 'immer' && !confirm(tr(`„${n.title}“ darf dann E-Mails, Antworten und Kalender-Einladungen jederzeit selbst senden und Drive-Dateien teilen – ohne dein OK. Wirklich?`, `"${n.title}" may then send emails, replies and calendar invitations on its own at any time and share Drive files – without your OK. Really?`))) return;
    n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' }), mailSend: mail as never };
    touch(s, n.id, 'bot', mail === 'immer' ? tr('E-Mail senden: dauerhaft erlaubt.', 'Send email: always allowed.') : tr('E-Mail senden: nur nach OK.', 'Send email: only after OK.'));
    return commit(false);
  }
  const cpick = t.getAttribute('data-chatpick');
  if (cpick && sel?.kind === 'node') {
    const ms = [...membersOf(sel.id)];
    const i = ms.findIndex((m) => m.runtime === 'chat');
    if (i >= 0) { ms[i] = { ...ms[i], chatModel: cpick }; setMembers(sel.id, ms); touch(s, sel.id, 'bot', tr(`Modell im Chat: ${cpick}.`, `Model in chat: ${cpick}.`)); }
    return commit(false);
  }
  const stp = t.closest('[data-steps]')?.getAttribute('data-steps');
  if (stp) { if (openSteps.has(stp)) openSteps.delete(stp); else openSteps.add(stp); renderPop(); return; }
  const mdel = t.getAttribute('data-mdel');
  const chair = t.closest('[data-chair]')?.getAttribute('data-chair');
  const madd = t.getAttribute('data-madd');
  const mopt = madd == null ? t.closest('[data-mopt]')?.getAttribute('data-mopt') : null;
  const ctask = t.getAttribute('data-ctask'), copen = t.getAttribute('data-copen'), creply = t.getAttribute('data-creply');
  if (ctask) { dgText({ cmd: 'task', args: [ctask, 'online'] }).then((txt) => copy(txt, tr('Auftrag kopiert – im Chat einfügen, Antwort mit ↩ zurückholen.', 'Task copied – paste it into the chat, bring the reply back with ↩.'))); return; }
  if (copen) { openChat(copen, t.closest('.msg')?.querySelector('[data-ctask]')?.getAttribute('data-ctask') ?? undefined); return; }
  if (creply) { replyKey = replyKey === creply ? null : creply; renderPop(); (document.getElementById('reply-text') as HTMLTextAreaElement | null)?.focus(); return; }
  const cdrop = t.getAttribute('data-cdrop');
  if (cdrop) { await fetch('/api/chat/discard', { method: 'POST', body: JSON.stringify({ key: cdrop }) }); note(tr('Wartende Frage verworfen.', 'Waiting question discarded.')); refresh(true); return; }
  if (sel?.kind === 'node' && (mdel != null || (chair != null && mdel == null) || mopt != null || madd != null)) {
    let ms = [...membersOf(sel.id)];
    const pick = (i: string) => { const o = OPTIONS()[Number(i)]; return { runtime: o.runtime, model: o.model }; };
    if (mdel != null) ms.splice(Number(mdel), 1);
    else if (madd != null) { ms.push(pick(madd)); modelMenu = false; }
    else if (mopt != null) { ms = [pick(mopt)]; modelMenu = false; }
    else if (chair != null && Number(chair) > 0) ms.unshift(...ms.splice(Number(chair), 1));
    if (!ms.length) ms = [pick('1')];
    setMembers(sel.id, ms);
    touch(s, sel.id, 'bot', tr(`Modelle: ${ms.map(mlabel).join(', ')}${ms.length > 1 ? ` (Vorsitz ${mlabel(ms[0])})` : ''}.`, `Models: ${ms.map(mlabel).join(', ')}${ms.length > 1 ? ` (chair ${mlabel(ms[0])})` : ''}.`));
    return commit(false);
  }
  if (run) { const p = s.branchPrompts.find((x) => x.id === run); if (p) send(p.text, 'vorlage'); return; }
  if (preset != null && sel?.kind === 'edge') {
    const p = addStanding(s, sel.id, s.promptPresets[Number(preset)], 'vorlage');
    note(p ? tr('Als dauerhafte Anweisung für diese Branch gesetzt. ▶ führt sie aus.', 'Set as a standing instruction for this branch. ▶ runs it.') : tr('Diese Anweisung ist hier schon gesetzt.', 'This instruction is already set here.'));
    menuOpen = false;
    return commit();
  }
  if (!a || !sel) return;
  if (a === 'bot' && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    n.isBot = !n.isBot;
    nodeMenu = null;
    touch(s, n.id, 'bot', n.isBot ? tr('Agent angelegt.', 'Agent created.') : tr('Agent entfernt.', 'Agent removed.'));
    commit();
  } else if (a === 'readremotefile' && sel.kind === 'node') {
    const fp = (t.closest('[data-id]') as HTMLElement).dataset.id!;
    await openRemoteReader(sel.id, fp);
  } else if (a === 'readfile' && sel.kind === 'node') {
    if (t.closest('a.dl')) return;
    const fp = (t.closest('[data-id]') as HTMLElement).dataset.id!;
    if (/\.(pdf|png|jpe?g|gif|webp|svg|html?)$/i.test(fp)) window.open(`/api/node-raw?id=${encodeURIComponent(sel.id)}&path=${encodeURIComponent(fp)}`, '_blank');
    else openReader(sel.id, fp);
  } else if (a === 'news') {
    const id = (t.closest('[data-id]') as HTMLElement).dataset.id!;
    if (newsOpen.has(id)) newsOpen.delete(id); else newsOpen.add(id);
    renderPop();
  } else if (a === 'popreset') {
    resetSize($('pop'), 'mind-pop-size'); nodeMenu = null; renderPop(); placePop(true);
  } else if (a === 'update' && sel.kind === 'node') {
    const id = sel.id;
    await store.saveNow();
    const r = await fetch('/api/bot/update', { method: 'POST', body: JSON.stringify({ nodeId: id }) }).catch(() => null);
    if (!r?.ok) { note(tr('Aktualisieren konnte nicht gestartet werden.', 'Update could not be started.')); return; }
    note(tr(`${nodeById(s, id)?.title} aktualisiert sich – Lage, Daten, Arbeitsanweisung, Unter-Bots.`, `${nodeById(s, id)?.title} is updating itself – situation, data, work instruction, sub-bots.`));
    refresh(true);
  } else if (a === 'reach' && sel.kind === 'node') {
    await reachPerson(sel.id, t.closest('[data-kind]')!.getAttribute('data-kind')!);
  } else if (a === 'reach-edit' && sel.kind === 'node') {
    await reachPerson(sel.id, 'mail', true); await reachPerson(sel.id, 'call', true); await reachPerson(sel.id, 'linkedin', true);
  } else if ((a === 'now-edit' || a === 'need-edit') && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!; const isNow = a === 'now-edit';
    const v = prompt(isNow ? tr(`Was macht ${n.title} gerade?`, `What is ${n.title} doing right now?`) : tr(`Was braucht ${n.title} gerade? (leer = nichts)`, `What does ${n.title} need right now? (empty = nothing)`), (isNow ? n.connectionNow?.text : n.connectionNeed?.text) ?? '')?.trim();
    if (v === undefined || v === ((isNow ? n.connectionNow?.text : n.connectionNeed?.text) ?? '')) return;
    const at = new Date().toISOString();
    if (isNow) { if (!v) return; if (n.connectionNow) (n.connectionNowHistory ??= []).push(n.connectionNow); n.connectionNow = { text: v, at, by: OWNER_ID }; }
    else if (v) n.connectionNeed = { text: v, at, by: OWNER_ID }; else delete n.connectionNeed;
    touch(s, n.id, 'bot', isNow ? tr(`Stand erneuert – ${v}`, `Status renewed – ${v}`) : tr(`Bedarf – ${v || 'keiner'}`, `Need – ${v || 'none'}`));
    commit();
  } else if ((a === 'personbot' || a === 'personview') && sel.kind === 'node') {
    if (a === 'personbot') contactBotView.add(sel.id); else contactBotView.delete(sel.id);
    renderPop(); placePop(true);
  } else if (a === 'mkbot' && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    const person = netPlane() && contactIds.has(n.id);
    n.isBot = true;
    // A contact's bot starts with a standing brief the owner can rewrite at will (≡ work instruction).
    if (person && !n.instruction) n.instruction = { text: tr(`Du bist der Bot für den Kontakt ${n.title}. Halte ${OWNER()} über diese Person auf dem Laufenden: neue Mails, Termine, Aktivitäten und öffentliche Neuigkeiten, jeweils mit Quelle. Halte Kurzlage und offene Punkte aktuell. Schreibe der Person nie selbst und sende nichts ohne ausdrückliches OK.`, `You are the bot for the contact ${n.title}. Keep ${OWNER()} up to date about this person: new emails, meetings, activity and public news, each with its source. Keep the short status and open points current. Never write to the person yourself and send nothing without an explicit OK.`), at: new Date().toISOString(), by: OWNER_ID };
    touch(s, n.id, 'bot', person ? tr('Kontakt zum Bot aufgewertet.', 'Contact promoted to a bot.') : tr('Agent angelegt.', 'Agent created.'));
    commit();
    if (person) note(tr(`${n.title} ist jetzt ein Bot. ↻ sucht Neues; Auftrag und Modell stehen im Bot-Fenster (🤖).`, `${n.title} is now a bot. ↻ looks for news; brief and model are in the bot window (🤖).`));
  } else if (a === 'instr' && sel.kind === 'node') {
    if (!nodeById(s, sel.id)?.isBot && chefOf(sel.id)) { sel = { kind: 'node', id: chefOf(sel.id)! }; nodeMenu = 'instr'; draw(); return; }
    nodeMenu = nodeMenu === 'instr' ? null : 'instr'; renderPop();
  } else if (a === 'uprompt') { nodeMenu = null; openRules();
  } else if (a === 'instr-save' && sel.kind === 'node') {
    const v = (document.getElementById('instr-text') as HTMLTextAreaElement).value.trim();
    nodeById(s, sel.id)!.instruction = v ? { text: v, at: new Date().toISOString(), by: OWNER_ID } : undefined;
    touch(s, sel.id, 'bearbeitung', tr(`Arbeitsanweisung von ${OWNER()} bearbeitet.`, `Work instruction edited by ${OWNER()}.`));
    nodeMenu = null; detailsOpen = true; note(tr('Arbeitsanweisung gespeichert.', 'Work instruction saved.')); commit(false);
  } else if (a === 'uprompt-save') {
    s.updatePrompt = (document.getElementById('uprompt-text') as HTMLTextAreaElement).value.trim() || undefined;
    nodeMenu = null; note(tr('Aktualisieren-Prompt gespeichert – gilt für alle Bots.', 'Update prompt saved – applies to all bots.')); commit(false);
  } else if (a === 'uprompt-reset') {
    (document.getElementById('uprompt-text') as HTMLTextAreaElement).value = defaultUpdatePrompt();
  } else if (a === 'close') { delete $('pop').dataset.dragged; sel = null; minimized = false; modelMenu = false; nodeMenu = null; rec?.stop(); draw();
  } else if (a === 'min') { minimized = !minimized; modelMenu = false; nodeMenu = null; renderPop();
  } else if (a === 'big') { big = !big; minimized = false; renderPop();
  } else if (a === 'pop-back') { try { localStorage.setItem('mind-pop-back', popBack() ? '0' : '1'); } catch { /* */ } renderPop();
  } else if (a === 'ck-at') { if (sel?.kind === 'node') { ckAt = sel.id; ckMore = false; cockpitSig = ''; } (document.activeElement as HTMLElement | null)?.blur(); openCockpit();
  } else if (a === 'totop') { (pop().querySelector('.body') as HTMLElement).scrollTo({ top: 0, behavior: 'smooth' });
  } else if (a === 'newsec' && sel.kind === 'node') {
    nodeMenu = null;
    await store.saveNow();
    await fetch('/api/bot/new-section', { method: 'POST', body: JSON.stringify({ nodeId: sel.id }) });
    note(tr('Bot fasst den Abschnitt zusammen und beginnt danach einen neuen.', 'The bot summarises the section and then starts a new one.'));
    refresh(true);
  } else if (a === 'mset') { modelMenu = modelMenu === 'set' ? false : 'set'; renderPop();
  } else if (a === 'mmore') { modelMenu = modelMenu === 'add' ? false : 'add'; renderPop();
  } else if (a === 'details') { detailsOpen = !detailsOpen; renderPop();
  } else if (a === 'why' && sel.kind === 'node') { askWhyUi(sel.id, (document.getElementById('why-q') as HTMLInputElement | null)?.value ?? '');
  } else if (a === 'summarize' && sel.kind === 'node') { send(SUMMARIZE(), 'vorlage');
  } else if (a === 'open-chat' && sel.kind === 'node') { openChat(sel.id);
  } else if (a === 'nmenu') { nodeMenu = nodeMenu ? null : 'menu'; renderPop();
  } else if (a === 'newchat' && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    const old = n.agentProfile?.chatUrl;
    if (!old || !confirm(tr('Alten Online-Chat archivieren und beim nächsten ↗ einen neuen beginnen?', 'Archive the old online chat and start a new one on the next ↗?'))) return;
    const day = new Date().toISOString().slice(0, 10);
    const sid = `chat:${n.id}:${Date.now().toString(36)}`;
    s.sources.push({ id: sid, title: tr(`Online-Chat bis ${day}`, `Online chat until ${day}`), kind: 'chat', date: day, link: old, path: null, location: tr(`archivierter Bot-Chat von ${n.title}`, `archived bot chat of ${n.title}`), excerpt: null });
    n.sourceIds.push(sid);
    n.agentProfile = { ...n.agentProfile!, chatUrl: undefined };
    touch(s, n.id, 'archiv', tr(`Online-Chat archiviert (${old}); nächster ↗ beginnt einen neuen.`, `Online chat archived (${old}); the next ↗ starts a new one.`), sid);
    nodeMenu = null;
    note(tr('Alter Chat archiviert. ↗ öffnet jetzt einen neuen Chat, der sich Stand und Verlauf über den Connector holt.', 'Old chat archived. ↗ now opens a new chat that fetches state and history via the connector.'));
    commit(false);
  } else if (a === 'cleanup') { openCleanup();
  } else if (a === 'sharewith' && sel.kind === 'node') {
    modelMenu = false; nodeMenu = 'share'; linkOut = ''; shareInfo = null; shareErr = ''; renderPop();
    try { const r = await (await fetch('/api/hub/contacts')).json(); shareInfo = r; shareErr = r.error ?? ''; if (r.error) shareInfo = null; } catch { shareErr = tr('Hub nicht erreichbar.', 'Hub not reachable.'); }
    if (!hub?.enabled && !shareInfo) shareErr = tr('Erst unter Regeln → Hub einen Hub verbinden.', 'Connect a hub first under Rules → Hub.');
    renderPop();
  } else if (a === 'sharewith-save' && sel.kind === 'node') {
    const ids = [...document.querySelectorAll<HTMLInputElement>('#pop [data-sharewith]')].filter((x) => x.checked).map((x) => x.dataset.sharewith!);
    const wr = [...document.querySelectorAll<HTMLInputElement>('#pop [data-sharewrite]')].filter((x) => x.checked).map((x) => x.dataset.sharewrite!).filter((x) => ids.includes(x));
    note((await dgText({ cmd: 'share-with', args: [sel.id, ...ids, ...(wr.length ? ['--write', ...wr] : [])], as: OWNER_ID, mandate: OWNER_ID })).trim());
    nodeMenu = null; return refresh(true);
  } else if (a === 'connect-link') {
    const txt = await dgText({ cmd: 'connect', args: [], as: OWNER_ID, mandate: OWNER_ID });
    const m = txt.match(/https?:\/\/\S+#\S+/); linkOut = m ? m[0] : ''; if (!m) note(txt.trim());
    if (m) copy(m[0], tr('Link kopiert – an die andere Person schicken.', 'Link copied – send it to the other person.'));
    renderPop(); const r2 = document.getElementById('r-link'); if (r2) loadHub();
  } else if (a === 'link-copy') { copy(linkOut, tr('Link kopiert.', 'Link copied.'));
  } else if ((a === 'share' || a === 'unshare' || a === 'leave') && sel.kind === 'node') {
    nodeMenu = null; renderPop();
    if (a === 'unshare' && !confirm(tr('Teilen beenden? Die andere Seite verliert den Spiegel.', 'Stop sharing? The other side loses the mirror.'))) return;
    const txt = await dgText({ cmd: a, args: [sel.id], as: OWNER_ID, mandate: OWNER_ID });
    if (a === 'share' && /#/.test(txt)) { const inv = txt.trim().split('\n').pop()!; copy(inv, tr('Einladung kopiert – an die andere Person schicken.', 'Invitation copied – send it to the other person.')); }
    else note(txt.trim());
    return refresh(true);
  } else if (a === 'reich') { modelMenu = false; nodeMenu = nodeMenu === 'reich' ? null : 'reich'; renderPop();
  } else if (a === 'reich-save' && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    const dirs = (document.getElementById('reich-dirs') as HTMLTextAreaElement).value.split('\n').map((x) => x.trim()).filter(Boolean);
    const bad = dirs.find((d) => !/^(~|\/)/.test(d));
    if (bad) { note(tr(`Pfad bitte absolut oder mit ~/ angeben: ${bad}`, `Please give the path as absolute or with ~/: ${bad}`)); return; }
    if (dirs.some((d) => /^~\/?$|^\/$|^\/Users\/[^/]+\/?$/.test(d)) && !confirm(tr('Ganzer Home-Ordner als Arbeitsordner – der Ast darf dann überall schreiben. Wirklich?', 'Entire home folder as work folder – the branch may then write anywhere. Really?'))) return;
    const priv = (document.getElementById('reich-priv') as HTMLInputElement).checked;
    const reads = (document.getElementById('reich-read') as HTMLInputElement).value.split(',').map((x) => x.trim()).filter(Boolean);
    const badRead = reads.find((x) => !nodeById(s, x)); if (badRead) { note(tr(`Knoten ${badRead} gibt es nicht.`, `Node ${badRead} does not exist.`)); return; }
    if (reads.length) n.readGrants = reads; else delete n.readGrants;
    if (dirs.length) n.workDirs = dirs; else delete n.workDirs;
    if (priv) n.private = true; else delete n.private;
    touch(s, n.id, 'bot', tr(`Reich: ${dirs.length ? `Arbeitsordner ${dirs.join(', ')}` : 'keine eigenen Arbeitsordner'}${priv ? ' · privat' : ''}.`, `Realm: ${dirs.length ? `work folders ${dirs.join(', ')}` : 'no own work folders'}${priv ? ' · private' : ''}.`));
    nodeMenu = null; note(tr('Reich gespeichert – gilt ab dem nächsten Lauf.', 'Realm saved – applies from the next run.'));
    commit(false);
  } else if (a === 'arch') { nodeMenu = 'archive'; renderPop(); (document.getElementById('arch-text') as HTMLTextAreaElement)?.focus();
  } else if (a === 'clink') { nodeMenu = 'link'; renderPop();
  } else if (a === 'ctx' && sel.kind === 'node') {
    const txt = await dgText({ cmd: 'show', args: [sel.id], as: OWNER_ID });
    nodeMenu = null; renderPop();
    copy(tr(`${txt}\n\n---\nKontext aus ${OWNER()}s Mind-Karte. Arbeite hier weiter; das Ergebnis archiviert ${OWNER()} danach am Knoten „${nodeById(s, sel.id)?.title}“.`, `${txt}\n\n---\nContext from ${OWNER()}'s Mind map. Continue working here; ${OWNER()} will then archive the result at the node "${nodeById(s, sel.id)?.title}".`), tr('Kontext kopiert – in einem neuen Chat einfügen.', 'Context copied – paste it into a new chat.'));
  } else if (a === 'arch-save' && sel.kind === 'node') {
    const text = (document.getElementById('arch-text') as HTMLTextAreaElement).value.trim();
    const link = (document.getElementById('arch-link') as HTMLInputElement).value.trim();
    if (!text) { note(tr('Erst den Chat-Auszug einfügen.', 'Paste the chat excerpt first.')); return; }
    const n = nodeById(s, sel.id)!;
    const id = `chat:${n.id}:${Date.now().toString(36)}`;
    const day = new Date().toISOString().slice(0, 10);
    s.sources.push({ id, title: `${tr('Chat-Auszug', 'Chat excerpt')} · ${day}${link ? ' · ' + (link.match(/claude|chatgpt|openai/)?.[0] ?? 'Chat') : ''}`, kind: 'chat', date: day, link, path: null, location: tr(`archiviert an ${n.title}`, `archived at ${n.title}`), excerpt: text, missing: link ? [] : [tr('Direktlink zum Chat', 'Direct link to the chat')] });
    n.sourceIds.push(id);
    touch(s, n.id, 'archiv', tr(`Chat-Auszug archiviert (${text.length} Zeichen).`, `Chat excerpt archived (${text.length} characters).`), id);
    nodeMenu = null;
    note(tr('Chat-Auszug am Knoten archiviert (Quelle, im Detail sichtbar).', 'Chat excerpt archived at the node (source, visible in the details).'));
    commit(false);
  } else if (a === 'clink-save' && sel.kind === 'node') {
    const v = (document.getElementById('chat-link') as HTMLInputElement).value.trim();
    if (v && !/^https:\/\/(claude\.ai|chatgpt\.com|chat\.openai\.com)\//.test(v)) { note(tr('Bitte einen claude.ai- oder chatgpt.com-Link.', 'Please enter a claude.ai or chatgpt.com link.')); return; }
    const n = nodeById(s, sel.id)!;
    n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' }), chatUrl: v || undefined };
    nodeMenu = null;
    note(v ? tr('↗ öffnet jetzt dieses Gespräch.', '↗ now opens this conversation.') : tr('Chat-Link entfernt.', 'Chat link removed.'));
    commit(false);
  } else if (a === 'runtime' && sel.kind === 'node') {
    const n = nodeById(s, sel.id)!;
    const next = RUNTIMES[(RUNTIMES.indexOf(runtimeOf(n.id)) + 1) % RUNTIMES.length];
    n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, model: '', workdir: '', allowedSourceIds: [], instructions: '' }), provider: next };
    commit(false);
  } else if (a === 'child') { childInput = !childInput; nodeMenu = null; renderPop(); }
  else if (a === 'fold' && sel.kind === 'node') {
    nodeMenu = null;
    if (collapsed.has(sel.id)) collapsed.delete(sel.id); else collapsed.add(sel.id);
    saveFold();
    draw();
  } else if (a === 'mic') toggleMic();
  else if (a === 'send') sendInput();
  else if (a === 'ok') { if (!t.closest('.off')) send('OK', 'text'); }
  else if (a === 'plus') { menuOpen = !menuOpen; renderPop(); }
  else if (a === 'save-preset') {
    const v = (document.getElementById('prompt') as HTMLInputElement)?.value.trim();
    if (!v) { note(tr('Erst Text eingeben, dann als Vorlage speichern.', 'Enter text first, then save as template.')); return; }
    if (!s.promptPresets.includes(v)) s.promptPresets.push(v);
    note(tr('Vorlage gespeichert.', 'Template saved.'));
    commit(false);
  }
});

$('pop').addEventListener('keydown', async (ev) => {
  const t = ev.target as HTMLInputElement;
  if (t.id === 'why-q' && ev.key === 'Enter' && sel?.kind === 'node') { ev.preventDefault(); return askWhyUi(sel.id, t.value); }
  if (t.id === 'chatlink-inline' && ev.key === 'Enter' && sel?.kind === 'node') {
    const v = t.value.trim();
    if (!/^https:\/\/(claude\.ai|chatgpt\.com|chat\.openai\.com)\//.test(v)) { note(tr('Bitte den Link aus der Adresszeile von claude.ai oder chatgpt.com einfügen.', 'Please paste the link from the address bar of claude.ai or chatgpt.com.')); return; }
    const n = nodeById(S(), sel.id)!;
    n.agentProfile = { ...(n.agentProfile ?? { name: `Bot ${n.title}`, provider: '', model: '', workdir: '', allowedSourceIds: [], instructions: '' }), chatUrl: v };
    askLink.delete(n.id);
    note(tr('Chat-Link gespeichert – ↗ führt bei diesem Knoten jetzt immer in diesen Chat.', 'Chat link saved – ↗ on this node now always leads to this chat.'));
    return commit(false);
  }
  if (t.id === 'chat-model' && ev.key === 'Enter' && sel?.kind === 'node') {
    const ms = [...membersOf(sel.id)];
    const i = Number(t.getAttribute('data-chatm'));
    ms[i] = { ...ms[i], chatModel: t.value.trim() || undefined };
    setMembers(sel.id, ms);
    note(tr('Modell im Chat gespeichert – wird bei Antworten mitprotokolliert.', 'Model in chat saved – it is logged along with replies.'));
    modelMenu = false;
    return commit(false);
  }
  if (t.id === 'reply-text' && ev.key === 'Enter' && (ev.metaKey || ev.ctrlKey) && replyKey && t.value.trim()) {
    const r = await dgText({ cmd: 'reply', args: [replyKey, t.value.trim()] });
    note(r.trim());
    replyKey = null;
    return refresh(true);
  }
  if (ev.key !== 'Enter') return;
  if (t.id === 'prompt'&&!ev.shiftKey) {ev.preventDefault();void sendInput();}
  if (t.id === 'child-title' && sel?.kind === 'node' && t.value.trim()) {
    const n = addChild(S(), sel.id, t.value.trim());
    if (sel.id === root(S()) && planeView() && plane && plane < 3) n.plane = plane;
    collapsed.delete(sel.id);
    childInput = false;
    sel = { kind: 'node', id: n.id };
    commit();
  }
});

document.addEventListener('keydown', (ev) => {
  if (ev.key === 'Escape') {
    if (!modelMenu && !nodeMenu && !menuOpen && !big && $('rules').hidden) delete $('pop').dataset.dragged;
    if (!$('rules').hidden) { $('rules').hidden = true; return; }
    if (!$('reader').hidden) { $('reader').hidden = true; return; }
    if (!$('cockpit').hidden) { $('cockpit').hidden = true; return; }
    if (modelMenu || nodeMenu || menuOpen) { modelMenu = false; nodeMenu = null; menuOpen = false; renderPop(); return; }
    if (big) { big = false; renderPop(); return; }
    if (focusId) { setFocus(null); return; }
    sel = null; rec?.stop(); draw();
  }
});

// Pan & Zoom
let drag: { x: number; y: number; vx: number; vy: number } | null = null;
let dragged = false;
let rotDrag: { a: number; rot: number } | null = null;
const angleAt = (x: number, y: number) => Math.atan2(y - view.y, x - view.x); // centre = owner (origin)
// The reach ring acts on its own: a click there must neither select nor drag the map.
for (const type of ['pointerdown', 'mousedown', 'click'] as const) svg.addEventListener(type, (ev) => {
  const b = (ev.target as Element).closest?.('[data-reach]'); if (!b) return;
  ev.stopPropagation(); ev.preventDefault();
  if (type === 'click') reachPerson(b.getAttribute('data-reach-id')!, b.getAttribute('data-reach')!);
}, true);
svg.addEventListener('pointerdown', (ev) => {
  if ((ev.target as Element).closest('[data-node],[data-edge],[data-voice]')||(connectionsView()&&networkHit(ev.clientX,ev.clientY,ev.target as Element))) return;
  if (ev.altKey && (connectionsView()||mode === 'circle') && !focusId) { rotDrag = { a: angleAt(ev.clientX, ev.clientY), rot:connectionsView()?connectionRot:rot }; dragged = false; return; }
  orbitFollow=null;
  drag = { x: ev.clientX, y: ev.clientY, vx: view.x, vy: view.y };
  dragged = false;
});
addEventListener('pointermove', (ev) => {
  if (!rotDrag) return;
  dragged = true;
  setRotation(rotDrag.rot + angleAt(ev.clientX, ev.clientY) - rotDrag.a);
});
addEventListener('pointerup', () => { rotDrag = null; });
addEventListener('pointermove', (ev) => {
  if (!drag) return;
  const dx = ev.clientX - drag.x, dy = ev.clientY - drag.y;
  if (Math.abs(dx) + Math.abs(dy) > 3) { dragged = true; svg.classList.add('panning'); }
  view.x = drag.vx + dx;
  view.y = drag.vy + dy;
  applyView();
});
addEventListener('pointerup', () => {
  drag = null;
  svg.classList.remove('panning');
  setTimeout(() => (dragged = false), 0);
});
svg.addEventListener('wheel', (ev) => {
  ev.preventDefault();
  orbitFollow=null;
  // pinch (ctrl) or mouse wheel zooms; trackpad swipe pans
  const mouseWheel = ev.deltaMode !== 0 || (ev.deltaX === 0 && Math.abs(ev.deltaY) >= 50);
  if (ev.ctrlKey || ev.metaKey || mouseWheel) {
    const f = Math.exp(-ev.deltaY * 0.0025);
    const k = Math.min(3, Math.max(0.25, view.k * f));
    view.x = ev.clientX - (ev.clientX - view.x) * (k / view.k);
    view.y = ev.clientY - (ev.clientY - view.y) * (k / view.k);
    view.k = k;
  } else {
    view.x -= ev.deltaX;
    view.y -= ev.deltaY;
  }
  applyView();
}, { passive: false });
addEventListener('resize', () => { fit(); placePop(true); });

// Drag the window by its header (stays put until it is closed)
let popDrag: { dx: number; dy: number } | null = null;
$('pop').addEventListener('pointerdown', (ev) => {
  const t = ev.target as HTMLElement;
  const r = $('pop').getBoundingClientRect();
  // bottom-right handle: lift the height limit so the window can be dragged as tall as desired
  if (!$('pop').classList.contains('big') && ev.clientX > r.right - 22 && ev.clientY > r.bottom - 22) { $('pop').style.maxHeight = 'none'; return; }
  if (!t.closest('.mhead, .head') || t.closest('[data-a], button, input, select, textarea, .dd-btn')) return;
  popDrag = { dx: ev.clientX - r.left, dy: ev.clientY - r.top };
  $('pop').classList.add('dragging');
  ev.preventDefault();
});
addEventListener('pointermove', (ev) => {
  if (!popDrag) return;
  const pop = $('pop');
  pop.style.left = `${Math.max(0, Math.min(innerWidth - 60, ev.clientX - popDrag.dx))}px`;
  pop.style.top = `${Math.max(0, Math.min(innerHeight - 40, ev.clientY - popDrag.dy))}px`;
  pop.dataset.dragged = pop.dataset.key ?? '';
});
addEventListener('pointerup', () => { if (popDrag) { popDrag = null; $('pop').classList.remove('dragging'); } });

// ───────── Rotation slider (right, vertical): full turn over its length; scrolling turns finely; double-click = 0 ─────────
function updateDial() {
  const sl = document.getElementById('rot-slider') as HTMLInputElement | null;
  if (sl && document.activeElement !== sl) sl.value = String(((connectionsView()?connectionRot:rot) * 180) / Math.PI);
}
{
  const sl = $('rot-slider') as HTMLInputElement;
  sl.addEventListener('input', () => setRotation((Number(sl.value) * Math.PI) / 180));
  // Blur only after a pointer drag; with the keyboard the focus must stay on the slider (WCAG 2.4.3).
  let byPointer = false;
  sl.addEventListener('pointerdown', () => { byPointer = true; });
  sl.addEventListener('change', () => { if (byPointer) sl.blur(); byPointer = false; });
  sl.addEventListener('dblclick', () => { setRotation(0); sl.value = '0'; });
  $('rotor').addEventListener('wheel', (ev) => { ev.preventDefault(); ev.stopPropagation(); setRotation((connectionsView()?connectionRot:rot) + ev.deltaY * 0.003); }, { passive: false });
}

// ───────── Planes: rotate about the vertical through the owner onto the next (perpendicular) circle plane ─────────
function updatePlaneBtn() {
  const b = $('plane-btn');
  const tot = planeTotal(S());
  if (plane < 0 || plane >= tot) plane = 0;
  b.hidden = false;
  if(focusId){b.textContent=tr('← Gesamtansicht','← Overview');b.title=tr('Fokus verlassen','Exit focus');}
  const cp=document.getElementById('connection-tools');if(cp)cp.hidden=true;
  const nm=document.getElementById('network-manager-btn');if(nm)nm.hidden=!connectionsView();
  if(!connectionsView()){hoverPointer=null;connectionHoverId=null;beltHitPoints.clear();orbitPlaying=false;orbitFollow=null;orbitCamera=0;satellitePlans=[];satelliteTrail=[];satellitePoints.clear();satelliteMoving=false;}orbitButton();
  for(const id of ['layout-btn','lines-btn','rotor']){const ctl=document.getElementById(id);if(ctl)ctl.hidden=id==='rotor'?!!focusId||(!connectionsView()&&mode!=='circle'):connectionsView();}
  updateDial();
  let routeInfo=document.getElementById('request-route-info');
  if(!routeInfo){routeInfo=document.createElement('div');routeInfo.id='request-route-info';document.body.appendChild(routeInfo);}
  routeInfo.hidden=!requestRoute||!connectionFocus();
  if(requestRoute&&connectionFocus()){const routes=requestRoute.path?[requestRoute.path]:shortestContactRoutes(S(),requestRoute.from,requestRoute.to);routeInfo.textContent=requestRoute.text+' | '+(requestRoute.path?tr('Ausgewählter Weg','Selected path'):routes.length+tr(' kürzeste Wege',' shortest paths'))+' · '+((routes[0]?.length??1)-1)+tr(' Verbindungen',' connections');}
  let explanation=document.getElementById('connection-route-explanation');
  if(!explanation){
    explanation=document.createElement('aside');explanation.id='connection-route-explanation';
    explanation.setAttribute('aria-live','polite');document.body.appendChild(explanation);
  }
  explanation.hidden=!connectionFocus();
  if(connectionFocus()){
    const state=S(),from=requestRoute?.from??root(state),to=requestRoute?.to??focusId!;
    const routes=requestRoute?.path?[requestRoute.path]:requestRoute?shortestContactRoutes(state,from,to):[contactPaths(state,from,to,8)].filter((p):p is string[]=>!!p);
    const name=(id:string)=>nodeById(state,id)?.title??id;
    const heading=document.createElement('strong');
    heading.textContent=(requestRoute?tr('Lösungsvorschlag: ','Suggested solution: '):tr('Kontakt: ','Contact: '))+name(to);
    const body=document.createElement('p');
    body.textContent=connectionExplanation(state,from,to,routes);
    explanation.replaceChildren(heading,body);
    if(requestRoute&&!requestRoute.path){
      const alternatives=document.createElement('div');alternatives.className='route-alternatives';
      const candidates=requestMatches(state,from,requestRoute.text).filter(m=>m.id!==to);
      if(candidates.length){
        const label=document.createElement('div');label.className='route-alt-heading';label.textContent=tr('Weitere mögliche Treffer','Other possible matches');alternatives.appendChild(label);
        for(const m of candidates.slice(0,3)){
          const item=document.createElement('button');item.type='button';item.className='route-alt-candidate';
          item.textContent=m.title+' · '+m.matchedLabels.join(', ')+(m.paths.length?' · '+(m.paths[0].length-1)+tr(' Verbindungen',' connections'):tr(' · kein bestätigter Weg',' · no confirmed path'));
          item.disabled=!m.paths.length;
          item.addEventListener('click',()=>{if(requestRoute&&m.paths.length)setFocus(m.id,{from,text:requestRoute.text,to:m.id});});
          alternatives.appendChild(item);
        }
      }
      if(alternatives.childElementCount)explanation.appendChild(alternatives);
    }
  }
  const empty = !netPlane() && !BRIDGE_IDS.some(id => bridgeOnPlane(id, plane) && nodeById(S(), id)) && !children(S(), root(S())).some((c) => (nodeById(S(), c)?.plane ?? 0) === plane);
  if(focusId)return;
  b.textContent = `⟳ ${planeName(S(), plane)}${empty ? tr(' (leer)', ' (empty)') : ''} · ${plane + 1}/${tot}`;
  b.title = tr(`Um die Senkrechte drehen: nächste Kreis-Ebene (Work / Life / Connections). Neue Hauptäste an ${OWNER()} landen auf der Ebene, die du gerade siehst.`, `Rotate about the vertical: next circle plane (Work / Life / Connections). New main branches on ${OWNER()} land on the plane you are currently viewing.`);
}
let flipping = false;
function flipPlane(to?: number) {
  if (flipping || focusId) return;
  const tot = planeTotal(S());
  const next = to ?? (plane + 1) % tot;
  if (next === plane) return;
  flipping = true;
  const fg = $('flip');
  const T = 420, t0 = performance.now();
  const step = (now: number) => {
    const u = Math.min(1, (now - t0) / T);
    if (u < 0.5) fg.setAttribute('transform', `scale(${Math.cos(u * Math.PI)},1)`);
    else {
      if (plane !== next) {
        plane = next;
        try { localStorage.setItem(PLANE_KEY, String(plane)); } catch { /* */ }
        if (!overview() && sel?.kind === 'node' && sel.id !== root(S()) && !sharedOnPlane(S(), sel.id) && planeOf(S(), sel.id) !== plane) sel = null;
        if (sel?.kind === 'edge') sel = null;
        draw();
        if (overview() && sel?.kind === 'node' && !pos.has(sel.id)) { sel = null; draw(); }
        fit(); updatePlaneBtn();
      }
      fg.setAttribute('transform', `scale(${Math.sin((u - 0.5) * Math.PI)},1)`);
    }
    if (u < 1) requestAnimationFrame(step);
    else { fg.removeAttribute('transform'); flipping = false; }
  };
  requestAnimationFrame(step);
}
$('plane-btn').addEventListener('click', (ev) => { ev.preventDefault(); if(focusId)setFocus(null);else flipPlane(); });
$('edges').addEventListener('click', (ev) => { const p = (ev.target as Element).closest('[data-plane]'); if (p) flipPlane(Number(p.getAttribute('data-plane'))); });

// ───────── Window sizes: drag bottom-right, size is remembered ─────────
function persistSize(el: HTMLElement, key: string, skip: () => boolean) {
  try { const v = JSON.parse(localStorage.getItem(key) ?? 'null'); if (v && v.w >= 240) { el.style.width = `${v.w}px`; if (v.h) el.style.height = `${v.h}px`; el.classList.add('sized'); } } catch { /* */ }
  let first = true;
  new ResizeObserver(() => {
    if (first) { first = false; return; }
    if (skip() || el.hidden || el.offsetWidth < 240 || !el.style.width) return;
    try { localStorage.setItem(key, JSON.stringify({ w: Math.round(el.offsetWidth), h: el.style.height ? Math.round(el.offsetHeight) : 0 })); } catch { /* */ }
    el.classList.add('sized');
  }).observe(el);
}
function resetSize(el: HTMLElement, key: string) { try { localStorage.removeItem(key); } catch { /* */ } el.style.width = ''; el.style.height = ''; el.classList.remove('sized'); }
persistSize($('pop'), 'mind-pop-size', () => $('pop').classList.contains('big'));
{ const rw = () => $('rules').querySelector('.rwrap') as HTMLElement | null; new MutationObserver(() => { const w = rw(); if (w && !w.dataset.sz) { w.dataset.sz = '1'; persistSize(w, 'mind-rules-size', () => false); } }).observe($('rules'), { childList: true }); }

const FOLD_KEY = 'quant-map-collapsed';
function saveFold() { try { localStorage.setItem(FOLD_KEY, JSON.stringify([...collapsed])); } catch { /* optional */ } }

(async () => {
  await store.load();
  applyLang();
  installConnectionTools();
  installNetworkManager();
  installGlobalDock();
  installVoiceChat({ refresh: () => refresh(true), select: (id: string) => { if (nodeById(S(), id)) { sel = { kind: 'node', id }; draw(); } }, setBusy: (b: boolean) => { if (voiceBusy !== b) { voiceBusy = b; draw(); } } });
  installConnectionHover();
installOrbit();
  const lb = document.createElement('a');
  lb.href = '#'; lb.id = 'layout-btn';
  const MODES = (): Record<Mode, [string, string]> => ({ circle: ['◯', tr('Kreis', 'Circle')], arc: ['◠', tr('Halbkreis', 'Semicircle')], ltr: ['→', tr('links nach rechts', 'left to right')] });
  const NEXT: Record<Mode, Mode> = { circle: 'arc', arc: 'ltr', ltr: 'circle' };
  const setLb = () => { lb.textContent = MODES()[mode][0]; lb.title = tr(`Ansicht: ${MODES()[mode][1]} – klicken für ${MODES()[NEXT[mode]][1]}`, `View: ${MODES()[mode][1]} – click for ${MODES()[NEXT[mode]][1]}`); $('rotor').hidden = mode !== 'circle'; updatePlaneBtn(); };
  setLb();
  lb.addEventListener('click', (ev) => { ev.preventDefault(); mode = NEXT[mode]; try { localStorage.setItem(LAYOUT_KEY, mode); } catch { /* */ } setLb(); draw(); fit(); });
  $('hud').prepend(lb);
  const ls = document.createElement('a');
  ls.href = '#'; ls.id = 'lines-btn';
  const LS = (): Record<string, [string, string]> => ({ curve: ['∿', tr('Linien: geschwungen', 'Lines: curved')], straight: ['╱', tr('Linien: gerade', 'Lines: straight')], step: ['⌐', tr('Linien: gestuft', 'Lines: stepped')] });
  const setLs = () => { ls.textContent = LS()[lineStyle][0]; ls.title = `${LS()[lineStyle][1]} – ${tr('klicken zum Wechseln', 'click to switch')}`; };
  setLs();
  ls.addEventListener('click', (ev) => { ev.preventDefault(); lineStyle = lineStyle === 'curve' ? 'straight' : lineStyle === 'straight' ? 'step' : 'curve'; try { localStorage.setItem(LINES_KEY, lineStyle); } catch { /* */ } setLs(); render(); });
  $('hud').prepend(ls);
  // Voice control of the view (voice-chat.ts → ui_anzeigen → view). Returns what is on screen now, for Claude.
  const vw = window as unknown as { __voiceView?: (a: Record<string, unknown>) => string; __voiceState?: () => string };
  /** Really go to a node: right plane (people → Connections), unfold its path, select it, centre and zoom. */
  const voiceGoTo = (id: string): string => {
    const s = S(), n = nodeById(s, id);
    if (!n) return tr(`Knoten „${id}“ gibt es nicht – nichts geändert.`, `Node "${id}" does not exist – nothing changed.`);
    $('cockpit').hidden = true; $('rules').hidden = true;
    if (people(s).some((p) => p.id === id)) {
      if (plane !== 2) { plane = 2; try { localStorage.setItem(PLANE_KEY, '2'); } catch { /* */ } }
      if (focusId) setFocus(null);
      // same as clicking the person: the camera flies there, turns with the orbit and zooms in
      sel = { kind: 'node', id }; draw(); followOrbitNode(id); orbitButton(); ensureOrbitFrame();
      return tr(`Connections: Kamera fährt zu „${n.title}“ und folgt der Person, Profil offen.`, `Connections: camera flies to "${n.title}" and follows the person, profile open.`);
    }
    if (focusId) setFocus(null);
    const p = planeOf(s, id);
    let moved = '';
    if (mode !== 'ltr' && p >= 0 && p !== plane && !sharedOnPlane(s, id) && !(overview() && pos.has(id))) { plane = p; try { localStorage.setItem(PLANE_KEY, String(p)); } catch { /* */ } moved = tr(` auf Ebene ${p + 1}`, ` on plane ${p + 1}`); }
    for (let e = s.edges.find((x) => x.primary && x.to === id); e; e = s.edges.find((x) => x.primary && x.to === e!.from)) collapsed.delete(e.from);
    sel = { kind: 'node', id }; draw();
    const q = pos.get(id);
    if (!q) return tr(`„${n.title}“ ausgewählt${moved}, ist aber in der aktuellen Ansicht nicht sichtbar.`, `"${n.title}" selected${moved}, but not visible in the current view.`);
    Object.assign(view, viewFor([q], 700, 560)); applyView(); placePop(true);
    return tr(`Zu „${n.title}“ gesprungen${moved}, zentriert und hereingezoomt, Knotenfenster offen.`, `Jumped to "${n.title}"${moved}, centred and zoomed in, node window open.`);
  };
  /** Smooth camera move (ease in-out) to a target view. */
  const tweenView = (to: { k: number; x: number; y: number }, ms = 900) => {
    const from = { ...view }, t0 = performance.now();
    const step = (now: number) => {
      const u = Math.min(1, (now - t0) / ms), e = u < 0.5 ? 4 * u * u * u : 1 - Math.pow(-2 * u + 2, 3) / 2;
      view.k = from.k + (to.k - from.k) * e; view.x = from.x + (to.x - from.x) * e; view.y = from.y + (to.y - from.y) * e;
      applyView(); if (u < 1) requestAnimationFrame(step); else placePop(true);
    };
    requestAnimationFrame(step);
  };
  const voiceCamera = (c: Record<string, unknown>): string => {
    const out: string[] = [];
    const id = c.fly_to ?? c.follow;
    if (id) {
      const s = S(), n = nodeById(s, String(id));
      if (!n) out.push(tr(`Knoten „${id}“ gibt es nicht`, `Node "${id}" does not exist`));
      else if (connectionsView() || people(s).some((p) => p.id === n.id)) out.push(voiceGoTo(n.id));
      else {
        const before = { ...view };
        out.push(voiceGoTo(n.id));
        const q = pos.get(n.id);
        if (q) { const k = typeof c.zoom === 'number' ? Math.min(3, Math.max(0.25, c.zoom)) : 1.6; Object.assign(view, before); applyView(); tweenView({ k, x: innerWidth / 2 - q.x * k, y: innerHeight / 2 - q.y * k }, Number(c.ms) || 1100); out.push(tr('Kamera fährt hin', 'Camera is flying there')); }
      }
    }
    if (typeof c.zoom === 'number' && !id) { const k = Math.min(3, Math.max(0.25, c.zoom)), cx = innerWidth / 2, cy = innerHeight / 2; tweenView({ k, x: cx - (cx - view.x) * (k / view.k), y: cy - (cy - view.y) * (k / view.k) }, Number(c.ms) || 800); out.push(tr(`Zoom auf ${k.toFixed(2)}`, `Zoom to ${k.toFixed(2)}`)); }
    if (typeof c.rotate === 'number') { const cur = connectionsView() ? connectionRot : rot; setRotation(cur + (c.rotate * Math.PI) / 180); out.push(tr(`um ${c.rotate}° gedreht`, `rotated by ${c.rotate}°`)); }
    if (c.orbit === 'play' || c.orbit === 'pause' || c.orbit === 'stop') {
      if (!connectionsView()) out.push(tr('Orbit gibt es nur in Connections (Ebene 3)', 'Orbit only exists in Connections (plane 3)'));
      else { (document.getElementById(`orbit-${c.orbit}`) as HTMLButtonElement | null)?.click(); out.push(c.orbit === 'play' ? tr('Orbit läuft', 'Orbit running') : c.orbit === 'pause' ? tr('Orbit pausiert', 'Orbit paused') : tr('Orbit gestoppt', 'Orbit stopped')); }
    }
    if (typeof c.speed === 'number') { const want = c.speed; let best = 0; orbitSpeeds.forEach((v, i) => { if (Math.abs(v - want) < Math.abs(orbitSpeeds[best] - want)) best = i; }); changeOrbitSpeed(best - orbitSpeedIndex); out.push(tr(`Orbit-Tempo ${orbitSpeeds[best]}×`, `Orbit speed ${orbitSpeeds[best]}×`)); }
    if (c.path) { const n = nodeById(S(), String(c.path)); if (n) { if (!netPlane()) plane = 2; setFocus(n.id); out.push(tr(`Verbindungsweg zu „${n.title}“`, `Connection path to "${n.title}"`)); } }
    if (c.reset) { if (focusId) setFocus(null); fit(); out.push(tr('Kamera zurück auf Gesamtbild', 'Camera back to the full view')); }
    return out.join(' · ');
  };
  vw.__voiceView = (a) => {
    const done: string[] = [];
    if (a.camera && typeof a.camera === 'object') done.push(voiceCamera(a.camera as Record<string, unknown>));
    if (a.node) done.push(voiceGoTo(String(a.node)));
    const L = String(a.layout ?? '');
    if (L === 'circle' || L === 'arc' || L === 'ltr') { mode = L; try { localStorage.setItem(LAYOUT_KEY, mode); } catch { /* */ } setLb(); draw(); fit(); done.push(tr(`Ansicht ${MODES()[mode][1]}`, `View ${MODES()[mode][1]}`)); }
    const LS2 = String(a.lines ?? '');
    if (LS2 === 'curve' || LS2 === 'straight' || LS2 === 'step') { lineStyle = LS2; try { localStorage.setItem(LINES_KEY, lineStyle); } catch { /* */ } setLs(); render(); done.push(LS()[lineStyle][1]); }
    if (typeof a.plane === 'number') { const to = Math.max(0, Math.min(planeTotal(S()) - 1, Math.round(a.plane) - 1)); if (focusId) setFocus(null); flipPlane(to); done.push(tr(`Ebene ${to + 1}`, `Plane ${to + 1}`)); }
    const ids = (v: unknown) => (Array.isArray(v) ? v : v ? [v] : []).map(String);
    const bad: string[] = [];
    for (const id of ids(a.collapse)) nodeById(S(), id) ? collapsed.add(id) : bad.push(id);
    for (const id of ids(a.expand)) nodeById(S(), id) ? collapsed.delete(id) : bad.push(id);
    if (a.collapse || a.expand) { draw(); done.push(tr('ein-/ausgeklappt', 'collapsed/expanded')); }
    if (bad.length) done.push(tr(`unbekannte Knoten: ${bad.join(', ')}`, `unknown nodes: ${bad.join(', ')}`));
    if (a.highlight !== undefined || a.clear_highlight) {
      voiceHl.clear(); for (const id of ids(a.highlight)) nodeById(S(), id) ? voiceHl.add(id) : bad.push(id);
      voiceDim = !!a.dim_others && voiceHl.size > 0;
      // highlighted nodes must be visible: unfold their paths
      for (const id of voiceHl) for (let e = S().edges.find((x) => x.primary && x.to === id); e; e = S().edges.find((x) => x.primary && x.to === e!.from)) collapsed.delete(e.from);
      draw(); done.push(voiceHl.size ? tr(`${voiceHl.size} Knoten hervorgehoben${voiceDim ? ', Rest ausgegraut' : ''}`, `${voiceHl.size} nodes highlighted${voiceDim ? ', rest greyed out' : ''}`) : tr('Hervorhebung aufgehoben', 'Highlight cleared'));
    }
    if (typeof a.zoom === 'number') { const k = Math.min(3, Math.max(0.25, a.zoom)), cx = innerWidth / 2, cy = innerHeight / 2; view.x = cx - (cx - view.x) * (k / view.k); view.y = cy - (cy - view.y) * (k / view.k); view.k = k; applyView(); done.push(`Zoom ${k.toFixed(2)}`); }
    else if (a.zoom === 'highlight' && voiceHl.size) { const pts = [...voiceHl].map((id) => pos.get(id)).filter(Boolean) as { x: number; y: number }[]; if (pts.length) { Object.assign(view, viewFor(pts, 520, 420)); applyView(); done.push(tr('auf Hervorgehobenes gezoomt', 'zoomed to the highlighted nodes')); } }
    const Z = String(a.zoom ?? '');
    if (Z === 'fit') { fit(); done.push(tr('alles im Bild', 'everything in view')); }
    else if (Z === 'in' || Z === 'out') {
      const f = Z === 'in' ? 1.4 : 1 / 1.4, k = Math.min(3, Math.max(0.25, view.k * f));
      const q = sel?.kind === 'node' ? pos.get(sel.id) : undefined; // zoom around the selected node, else the centre
      const cx = q ? q.x * view.k + view.x : innerWidth / 2, cy = q ? q.y * view.k + view.y : innerHeight / 2;
      view.x = cx - (cx - view.x) * (k / view.k); view.y = cy - (cy - view.y) * (k / view.k); view.k = k; applyView();
      done.push(Z === 'in' ? tr('hereingezoomt', 'zoomed in') : tr('herausgezoomt', 'zoomed out'));
    }
    const O = String(a.open ?? '');
    if (O === 'cockpit') { openCockpit(); done.push(tr('Cockpit offen', 'Cockpit open')); } else if (O === 'rules') { openRules(); done.push(tr('Regeln offen', 'Rules open')); } else if (O === '3d') { location.href = '/3d.html'; done.push(tr('3D-Ansicht', '3D view')); }
    else if (O === 'none') { $('cockpit').hidden = true; $('rules').hidden = true; if (focusId) setFocus(null); sel = null; $('pop').hidden = true; draw(); done.push(tr('alles geschlossen', 'everything closed')); }
    return done.join(' · ');
  };
  vw.__voiceState = () => {
    const open = [!$('cockpit').hidden && 'Cockpit', !$('rules').hidden && tr('Regeln', 'Rules'), !$('pop').hidden && sel?.kind === 'node' && tr(`Knotenfenster „${nodeById(S(), sel.id)?.title}“ [${sel.id}]`, `Node window "${nodeById(S(), sel.id)?.title}" [${sel.id}]`)].filter(Boolean).join(', ');
    return tr(`Ansicht ${MODES()[mode][1]} (${mode}), Linien ${LS()[lineStyle][1]}, Ebene „${$('plane-btn').textContent}“, Zoom ${view.k.toFixed(2)}${collapsed.size ? `, eingeklappt: ${[...collapsed].slice(0, 12).join(', ')}` : ''}${focusId ? `, Fokus auf ${focusId}` : ''}. Offen: ${open || 'nichts'}.`,
      `View ${MODES()[mode][1]} (${mode}), lines ${LS()[lineStyle][1]}, plane "${$('plane-btn').textContent}", zoom ${view.k.toFixed(2)}${collapsed.size ? `, collapsed: ${[...collapsed].slice(0, 12).join(', ')}` : ''}${focusId ? `, focus on ${focusId}` : ''}. Open: ${open || 'nothing'}.`);
  };
  { const cb = document.createElement('a'); cb.href = '#'; cb.textContent = 'Cockpit'; cb.title = tr('Wo du gebraucht wirst, Bei-OK-Liste, Autorun', 'Where you are needed, On-OK list, autorun'); cb.addEventListener('click', (ev) => { ev.preventDefault(); openCockpit(); }); $('rules-btn').before(cb); }
  fetch('/api/health').then((r) => r.json()).then((h) => {
    if (location.port && location.port !== '5180') {
      const b = document.createElement('span');
      b.className = 'testbadge';
      b.textContent = tr('Test-Instanz', 'Test instance');
      b.title = `${tr('Nicht deine Live-Daten', 'Not your live data')}: ${h.dataDir}`;
      $('hud').prepend(b);
    }
  }).catch(() => {});
  store.onConflict = () => { store.dirty = false; refresh(true); };
  try {
    const f = localStorage.getItem(FOLD_KEY);
    (f ? JSON.parse(f) : []).forEach((x: string) => collapsed.add(x));
  } catch { /* empty */ }
  S().botMessages.forEach((m) => spokenMsgs.add(m.id));
  updateDial();
  loadTts();
  draw();
  fit();
  const params=new URLSearchParams(location.search);
  const requestedFocus=params.get('focus'),requestedPath=params.get('path')?.split(',')??[];
  const validPath=requestedPath.length>=2&&new Set(requestedPath).size===requestedPath.length&&requestedPath.every(id=>!!nodeById(S(),id))&&requestedPath.slice(1).every((id,i)=>S().edges.some(e=>!e.primary&&['FRIEND','KENNT','VATER_VON','FAMILIE','EHE','ELTERNTEIL','HISTORISCHE_VERMITTLUNG'].includes(e.type)&&((e.from===requestedPath[i]&&e.to===id)||(e.to===requestedPath[i]&&e.from===id))));
  if(validPath){
    plane=2;draw();fit();const to=requestedPath.at(-1)!;
    setFocus(to,{from:requestedPath[0],to,text:tr('Ausgewählter Kontaktweg','Selected contact path'),path:requestedPath});
    history.replaceState(null,'',location.pathname);
  }else if(requestedFocus&&nodeById(S(),requestedFocus)){const p=planeOf(S(),requestedFocus);if(p>=0&&p<3)plane=p;draw();fit();setFocus(requestedFocus);history.replaceState(null,'',location.pathname);}
  setInterval(() => refresh(), 1500);
  setInterval(() => {
    spinIdx++;
    document.querySelectorAll('#pop .spin .word').forEach((w) => (w.textContent = SPIN_WORDS()[spinIdx % SPIN_WORDS().length]));
  }, 2600);
  (window as unknown as { __map: unknown }).__map = { store, sel: () => sel };
})();
