
"use strict";
const data = window.busMapData;
const byId = id => document.getElementById(id);
const canvas = byId("map"), ctx = canvas.getContext("2d");
const base = document.createElement("canvas"), bg = base.getContext("2d");
const routeCanvas = document.createElement("canvas"), routeContext = routeCanvas.getContext("2d");
const groundPaths = new WeakMap();
const map = byId("stage"), format = new Intl.NumberFormat("zh-TW");
const palette = [[0,[52,205,232]],[800,[112,230,181]],[3000,[247,221,116]],[9000,[249,151,70]]];
const maximumPitch = 1.22;
const view = {x:-385, y:-45, scale:0, a:0, pitch:0, w:0, h:0, pixel:1};
const routeReforms = {
  three:{month:"2026-03", before:"舊3", after:["103"], label:"舊 3 → 103（3/25）"},
  five:{month:"2026-08", before:"舊5（改制前）", after:["105","25"], label:"舊 5 → 105、25（8/21）"},
};
let edges = [], points = [], visibleLines = [], visiblePoints = [], selected = null;
let shownEdges = [];
const routeShapes=(data.routeShapes || []).map(route=>({...route,paths:Object.values(route.directions).flat()}));
const routeOpacity=.2;
let selectedRouteShape=null;
const stationGroups = {stop:new Map(),destination:new Map()};
let drag = null, lastFrame = null, baseDirty = true;
let referencePoints = [];

function projected([x,y], z=0) {
  x -= view.x; y -= view.y;
  const cos = Math.cos(view.a), sin = Math.sin(view.a);
  return [view.w*.5 + (x*cos-y*sin)*view.scale, view.h*.53 - ((x*sin+y*cos)*Math.cos(view.pitch)+z*Math.sin(view.pitch))*view.scale];
}

function invalidate(background=false) {
  baseDirty ||= background;
  if (lastFrame === null) lastFrame = requestAnimationFrame(draw);
}

function option(value, title) { return new Option(title, value); }

function stationKey(name) {
  return name.normalize("NFKC").replaceAll("臺","台").replace(/\s+/g,"");
}

function groupStations(field, side) {
  const groups=stationGroups[field];
  groups.clear();
  for(const point of points.filter(p=>p[side])){
    const key=stationKey(point.name);
    if(!groups.has(key)) groups.set(key,{key,field,side,name:point.name,ids:new Set(),members:[],total:0});
    const group=groups.get(key);
    group.ids.add(point.id);
    group.members.push(point);
    group.total+=point[side];
  }
  return [...groups.values()].sort((a,b)=>a.name.localeCompare(b.name,"zh-Hant"));
}

const heatColors=["#26343f","#203d3e","#23594c","#267a5b","#55a976","#a9e59a"];
const heatThresholds=[1,10,100,500,2000];
function heatStation(id) {
  const name=data.nodes[id].name.replaceAll("(","（").replaceAll(")","）");
  return name.startsWith("巴克禮公園") ? "巴克禮公園（長榮酒店）" : name;
}

function renderHeatmap() {
  const route=byId("route").selectedOptions[0].textContent;
  const grid=byId("heat-grid");
  grid.replaceChildren();
  byId("heat-meta").textContent=byId("period-label").textContent+" · "+route+" · "+byId("totals").textContent;
  if(!edges.length){
    grid.textContent=byId("summary").textContent;
    byId("heat-legend").replaceChildren();
    return;
  }
  const starts=new Map(), ends=new Map(), matrix=new Map();
  for(const edge of edges){
    const start=heatStation(edge.a),end=heatStation(edge.b);
    starts.set(start,(starts.get(start)||0)+edge.n);
    ends.set(end,(ends.get(end)||0)+edge.n);
    if(!matrix.has(start)) matrix.set(start,new Map());
    const counts=matrix.get(start);
    counts.set(end,(counts.get(end)||0)+edge.n);
  }
  const ordered=totals=>[...totals.keys()].sort((a,b)=>totals.get(b)-totals.get(a)||a.localeCompare(b,"zh-Hant"));
  const allStarts=ordered(starts), endNames=ordered(ends), shown=allStarts.slice(0,14);
  const rows=shown.map(label=>({label,counts:endNames.map(end=>matrix.get(label).get(end)||0)}));
  if(allStarts.length>shown.length){
    const other=allStarts.slice(shown.length);
    rows.push({label:"其他上車站（合計）",counts:endNames.map(end=>
      other.reduce((sum,start)=>sum+(matrix.get(start).get(end)||0),0))});
  }
  const table=document.createElement("table");
  table.className="heat-grid";
  table.setAttribute("aria-label","上車站與下車站人次矩陣");
  function cell(row,tag,value,className=""){
    const node=document.createElement(tag);
    node.textContent=value;
    node.className=className;
    row.append(node);
    return node;
  }
  const header=table.createTHead().insertRow();
  for(const label of ["上車站／下車站",...endNames,"合計"]) cell(header,"th",label).scope="col";
  const body=table.createTBody();
  for(const {label,counts} of rows){
    const row=body.insertRow();
    cell(row,"th",label).scope="row";
    counts.forEach((count,index)=>{
      const bin=heatThresholds.filter(minimum=>count>=minimum).length;
      const node=cell(row,"td",count?format.format(count):"–");
      node.style.backgroundColor=heatColors[bin];
      if(bin>=4) node.style.color="#152821";
      node.title=label+" → "+endNames[index]+"："+format.format(count)+" 人次";
    });
    cell(row,"td",format.format(counts.reduce((a,b)=>a+b,0)),"heat-total");
  }
  const footer=table.createTFoot().insertRow();
  cell(footer,"th","下車合計").scope="row";
  for(const name of endNames) cell(footer,"td",format.format(ends.get(name)),"heat-total");
  cell(footer,"td",format.format(edges.reduce((sum,e)=>sum+e.n,0)),"heat-total").id="heat-total";
  grid.append(table);
  const legend=["0","1–9","10–99","100–499","500–1,999","2,000 以上"].map((text,i)=>{
    const key=document.createElement("span");
    key.className="heat-key";key.style.setProperty("--swatch",heatColors[i]);key.textContent=text;
    return key;
  });
  byId("heat-legend").replaceChildren(...legend);
}

function routePeriod(reform, month) {
  const before = !month || month<=reform.month;
  const after = !month || month>=reform.month;
  return {before,after, ids:[...(before?[reform.before]:[]),...(after?reform.after:[])]};
}

function updateFlowThreshold() {
  const threshold=Number(byId("min-flow").value);
  shownEdges=edges.filter(edge=>edge.n>=threshold);
  byId("flow-value").textContent=format.format(threshold)+" 人次";
  byId("flow-value").setAttribute("aria-label","編輯連線最低人次："+threshold);
  byId("flow-count").textContent=shownEdges.length ?
    "顯示 "+format.format(shownEdges.length)+"／"+format.format(edges.length)+" 條連線" :
    edges.length ? "此門檻無連線，可往左調低" : "此路線無可辨識連線";
  if(selected?.edge && !shownEdges.includes(selected.edge)) select(null);
  invalidate();
}

function resetData(rebuildRoutes, preserveView=false) {
  const previousSelection = preserveView ? selected : null;
  const records = data.links.filter(e => e.g === 0);
  const selectedMonth = byId("month").value;
  const monthIndex = (data.months || []).indexOf(selectedMonth);
  const three = routePeriod(routeReforms.three,selectedMonth);
  const five = routePeriod(routeReforms.five,selectedMonth);
  byId("period-label").textContent = monthIndex < 0 ? "2025/11/01 – 2026/10/31" :
    selectedMonth.replace("-", " 年 ") + " 月";
  if (rebuildRoutes) {
    const control=byId("route");
    const previous=preserveView ? control.value : "";
    const routes = [...new Set(records.map(e=>e.r))].sort((a,b)=>a.localeCompare(b,"zh-Hant",{numeric:true}));
    const otherRoutes=routes.filter(r=>r!=="103" && r!==routeReforms.five.before);
    const reformOptions=[
      option("103",three.before && three.after ? "舊 3 路／103 路" : three.before ?
        "舊 3 路（改制前）" : "103 路（改制後）"),
      option("former-five",five.before && five.after ? "舊 5 路／105、25 路" : five.before ?
        "舊 5 路（改制前）" : "105、25 路（改制後）"),
      ...(five.after?routeReforms.five.after.map(r=>option(r,r+"（票證缺值）")):[]),
    ];
    control.replaceChildren(option("", "全部路線"), ...reformOptions, ...otherRoutes.map(r=>option(r,r)));
    const next=!five.after && routeReforms.five.after.includes(previous) ? "former-five" : previous;
    if(Array.from(control.options).some(item=>item.value===next)) control.value=next;
  }
  const route = byId("route").value;
  selectedRouteShape=(route!=="103" || three.after) ?
    routeShapes.find(shape=>shape.name===route) || null : null;
  byId("route-key").hidden=!selectedRouteShape;
  if(selectedRouteShape){
    byId("route-swatch").style.setProperty("--route-color",selectedRouteShape.color);
    byId("route-swatch").style.opacity=routeOpacity;
    byId("route-key-label").textContent=selectedRouteShape.name+" 現行路線 · "+format.format(routeOpacity*100)+"% 不透明度";
    byId("route-key").title=data.routeShapesSource;
  }
  const familyRoutes = route==="103" ? three.ids : route==="former-five" ? five.ids : null;
  const applicable = new Set([...three.ids,...five.ids]);
  const reformIds = new Set(Object.values(routeReforms).flatMap(r=>[r.before,...r.after]));
  const routeRecords = records.filter(e=>(!reformIds.has(e.r) || applicable.has(e.r)) &&
    (!route || (familyRoutes ? familyRoutes.includes(e.r) : e.r===route)));
  edges = (monthIndex < 0 ? routeRecords : routeRecords.map(e=>({...e,n:e.monthly[monthIndex]})))
    .filter(e=>e.n>0).sort((a,b)=>a.n-b.n);
  const starts = new Map(), ends = new Map();
  for (const e of edges) {
    starts.set(e.a,(starts.get(e.a)||0)+e.n);
    ends.set(e.b,(ends.get(e.b)||0)+e.n);
  }
  points = [...new Set([...starts.keys(), ...ends.keys()])].map(id=>({
    ...data.nodes[id], out: starts.get(id)||0, in: ends.get(id)||0
  }));
  const unique = (values) => new Set(values).size;
  const total = edges.reduce((a,b)=>a+b.n,0);
  const lacksOldThree = three.before && (!route || route==="103");
  const lacksNewFive = five.after && (!route || route==="former-five" || routeReforms.five.after.includes(route));
  const missing = !edges.length && !!route && (lacksOldThree || lacksNewFive);
  const notices=[];
  if(lacksOldThree) notices.push("舊 3 缺可辨識的計畫區下車紀錄");
  if(lacksNewFive) notices.push("105、25 計畫區下車量缺值");
  const reformStatus=byId("reform-status");
  reformStatus.textContent=
    [three.before && three.after ? routeReforms.three.label : "",
     five.before && five.after ? routeReforms.five.label : "",...notices].filter(Boolean).join("。");
  reformStatus.hidden=!reformStatus.textContent;
  byId("totals").textContent = missing ? "票證資料缺值" :
    format.format(total) + " 下車人次";
  byId("summary").textContent = edges.length ? format.format(starts.size) + " 個上車站牌・" +
    format.format(ends.size) + " 個下車站牌・" + format.format(unique(edges.map(e=>e.a+"/"+e.b))) + " 組起訖" :
    "本期間無可辨識的計畫區下車紀錄";
  for(const [field, side, placeholder] of [["stop","out","選擇上車站"],["destination","in","選擇下車站"]]){
    const stations = groupStations(field,side);
    const control=byId(field);
    const previousValue=preserveView ? control.value : "";
    control.replaceChildren(option("",stations.length ? placeholder : "這條路線無可定位站牌"),
      ...stations.map(p=>option(p.key,p.name)));
    if(stationGroups[field].has(previousValue)) control.value=previousValue;
    control.disabled=!stations.length;
  }
  let matched = null;
  if(previousSelection?.field){
    matched=stationGroups[previousSelection.field].get(previousSelection.key) || null;
  }else if(previousSelection?.id){
    matched = points.find(point=>point.id===previousSelection.id) || null;
  }else if(previousSelection?.edge){
    const {a,b,r}=previousSelection.edge;
    const edge=edges.find(e=>e.a===a && e.b===b && e.r===r);
    if(edge) matched={edge};
  }
  byId("tip").hidden=true;
  select(matched);
  updateFlowThreshold();
  if(!preserveView) fit();
}

function fit() {
  if(!view.w || !view.h) return;
  let fitted = points.length ? points : referencePoints;
  const within = points.filter(p=>Math.hypot(...p.p)<13200);
  if(within.length) fitted = within;
  const xs = fitted.map(p=>p.p[0]), ys = fitted.map(p=>p.p[1]);
  view.x = (Math.min(...xs)+Math.max(...xs))/2;
  view.y = (Math.min(...ys)+Math.max(...ys))/2;
  view.scale = 1;
  const screen = fitted.map(p=>projected(p.p));
  const spread = [[0,view.w],[1,view.h]].map(([i,size])=>
    Math.max(...screen.map(p=>Math.abs(p[i]-(i===0?view.w*.5:view.h*.53))))/view.scale/size);
  view.scale = Math.min(0.28, 0.39 / Math.max(...spread,0.000001));
  byId("view-name").textContent = "市區近看";
  invalidate(true);
}

function resize() {
  const r = map.getBoundingClientRect();
  view.w=r.width; view.h=r.height; view.pixel=Math.min(window.devicePixelRatio||1,2);
  if(!view.scale && view.w && view.h) view.scale=Math.min(view.w/20500,view.h/13200);
  canvas.width=base.width=Math.round(r.width*view.pixel);
  canvas.height=base.height=Math.round(r.height*view.pixel);
  ctx.setTransform(view.pixel,0,0,view.pixel,0,0);
  bg.setTransform(view.pixel,0,0,view.pixel,0,0);
  if(view.scale) invalidate(true);
}

function groundPath(paths) {
  let cached=groundPaths.get(paths);
  if(cached) return cached;
  cached=new Path2D();
  for(const path of paths){
    cached.moveTo(path[0],path[1]);
    for(let i=2;i<path.length;i+=2) cached.lineTo(path[i],path[i+1]);
  }
  groundPaths.set(paths,cached);
  return cached;
}

function groundTransform(pixel) {
  const [ox,oy]=projected([0,0]);
  const scale=view.scale*pixel,c=Math.cos(view.a),s=Math.sin(view.a),tilt=Math.cos(view.pitch);
  return [scale*c,-scale*s*tilt,-scale*s,-scale*c*tilt,ox*pixel,oy*pixel];
}

function strokes(paths, color, width, dash=[]) {
  bg.strokeStyle=color;
  bg.lineWidth=width/view.scale;
  bg.setLineDash(dash.map(length=>length/view.scale));
  bg.stroke(groundPath(paths));
  bg.setLineDash([]);
}

function groundAreas(paths, color) {
  bg.fillStyle=color;
  bg.fill(groundPath(paths));
}

function drawBase() {
  bg.setTransform(view.pixel,0,0,view.pixel,0,0);
  const wash=bg.createRadialGradient(view.w*.57,view.h*.55,35,view.w*.57,view.h*.55,Math.max(view.w,view.h)*.68);
  wash.addColorStop(0,"#182024"); wash.addColorStop(1,"#0c1113");
  bg.fillStyle=wash; bg.fillRect(0,0,view.w,view.h);
  bg.lineJoin="round"; bg.lineCap="round";
  // Transform the cached, ground-coordinate paths together. Only the camera
  // changes when panning, rotating or zooming.
  bg.save();
  bg.setTransform(...groundTransform(view.pixel));
  if(data.osm){
    const osm=data.osm;
    groundAreas(osm.parks,"#172322");
    groundAreas(osm.water,"#13252e");
    if(view.scale>.075) groundAreas(osm.buildings,"#25292a");
    strokes(osm.rivers,"#253c47",view.scale>.045?1.85:.85);
    if(view.scale>.022) strokes(osm.minor,"#272d2f",view.scale>.08?.95:.65);
    strokes(osm.streets,"#373e41",view.scale>.035?1.35:.6);
    strokes(osm.main,"#4b5152",view.scale>.035?2.1:1.05);
    strokes(osm.rail,"#50565a",.9,[2,4]);
  } else {
    if(view.scale>.016) strokes(data.secondary,"#2b3536",.82);
    strokes(data.primary,"#323b3c",view.scale>.04?1.35:.85);
    strokes(data.districts,"#57727488",.85,[3,5]);
    strokes(data.rail,"#78888770",1.05,[2,4]);
  }
  strokes(data.area,"#9cf2db9e",1.4,[5,3]);
  bg.restore();
  if(!data.osm){
    bg.fillStyle="#a7bbb78c"; bg.font='13px "Microsoft JhengHei",sans-serif'; bg.textAlign="center";
    for(const [name,p] of data.districtNames) bg.fillText(name,...projected(p));
  }
  const site=projected([0,0]);
  bg.fillStyle="#b2dad0"; bg.font='12px "Microsoft JhengHei",sans-serif';bg.textAlign="center";
  bg.fillText("計畫區",site[0],site[1]+19);
}

function color(m, alpha) {
  const i=palette.findIndex(([distance])=>distance>m);
  if(i<0) return `rgba(${palette.at(-1)[1]},${alpha})`;
  const [a,one]=palette[i-1], [b,two]=palette[i], fraction=(m-a)/(b-a);
  const channels=one.map((v,j)=>Math.round(v+(two[j]-v)*fraction));
  return `rgba(${channels},${alpha})`;
}

function arc(edge) {
  const a=data.nodes[edge.a].p, b=data.nodes[edge.b].p;
  const height=Math.min(3400,Math.max(edge.m*.34,15));
  const steps=edge.m>4500?38:22;
  const path=[];
  for(let i=0;i<=steps;i++) {
    const t=i/steps, z=4*height*t*(1-t);
    path.push(projected([a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t],z));
  }
  return path;
}

function overview() {
  if(view.w<510 || points.length<2) return;
  const w=145,h=174,l=view.w-w-21,t=view.h-h-42;
  const xs=points.map(p=>p.p[0]),ys=points.map(p=>p.p[1]);
  const xmin=Math.min(...xs),xmax=Math.max(...xs),ymin=Math.min(...ys),ymax=Math.max(...ys);
  const scale=Math.min((w-26)/Math.max(100,xmax-xmin),(h-48)/Math.max(100,ymax-ymin));
  const px=p=>[l+w/2+(p[0]-(xmin+xmax)/2)*scale,t+(h+22)/2-(p[1]-(ymin+ymax)/2)*scale];
  ctx.fillStyle="#10191def";ctx.strokeStyle="#4e6869";ctx.lineWidth=1;
  ctx.beginPath();ctx.roundRect(l,t,w,h,9);ctx.fill();ctx.stroke();
  ctx.save();ctx.beginPath();ctx.rect(l+8,t+28,w-16,h-36);ctx.clip();
  ctx.strokeStyle="#4a6b6b";ctx.lineWidth=.55;
  for(const path of data.districts){
    ctx.beginPath();
    for(let i=0;i<path.length;i+=2){
      const xy=px([path[i],path[i+1]]);if(i)ctx.lineTo(...xy);else ctx.moveTo(...xy);
    }
    ctx.stroke();
  }
  for(const p of points){
    ctx.fillStyle=p.in?"#ffda83":"#66ded2";ctx.beginPath();ctx.arc(...px(p.p),1.45,0,Math.PI*2);ctx.fill();
  }
  ctx.restore();
  ctx.textAlign="left";ctx.font='12px "Microsoft JhengHei",sans-serif';ctx.fillStyle="#c3dad7";
  ctx.fillText("全部站牌位置",l+12,t+19);
}

function drawRouteShapes(){
  if(!selectedRouteShape) return;
  if(routeCanvas.width!==canvas.width || routeCanvas.height!==canvas.height){
    routeCanvas.width=canvas.width;
    routeCanvas.height=canvas.height;
  }
  routeContext.setTransform(view.pixel,0,0,view.pixel,0,0);
  routeContext.clearRect(0,0,view.w+1,view.h+1);
  routeContext.lineCap="round";
  routeContext.lineJoin="round";
  const path=new Path2D();
  path.addPath(groundPath(selectedRouteShape.paths),new DOMMatrix(groundTransform(1)));
  routeContext.lineWidth=8.5;
  routeContext.strokeStyle="#10171d";
  routeContext.stroke(path);
  routeContext.lineWidth=5.8;
  routeContext.strokeStyle=selectedRouteShape.color;
  routeContext.stroke(path);
  ctx.save();
  ctx.globalAlpha=routeOpacity;
  ctx.drawImage(routeCanvas,0,0,view.w,view.h);
  ctx.restore();
}

function draw() {
  lastFrame=null;
  if(baseDirty){drawBase();baseDirty=false;}
  ctx.drawImage(base,0,0,view.w,view.h);
  ctx.lineCap="round"; ctx.lineJoin="round";
  visibleLines=[]; visiblePoints=[];
  for(const edge of shownEdges) {
    const path=arc(edge);
    const active=selected?.edge===edge || selected?.id===edge.a || selected?.id===edge.b ||
      selected?.ids?.has(selected.side==="out"?edge.a:edge.b);
    const alpha=selected?(active ? .97 : .14):Math.min(.67,.29+Math.log10(edge.n+1)*.10);
    const width=(active?1.5:0)+.85+Math.log10(edge.n+1)*.62;
    ctx.lineWidth=width;
    path.slice(1).forEach((p,i)=>{
      ctx.strokeStyle=color(edge.m*(i+.5)/(path.length-1),alpha);
      ctx.beginPath();ctx.moveTo(...path[i]);ctx.lineTo(...p);ctx.stroke();
    });
    visibleLines.push({edge,path});
  }
  drawRouteShapes();
  const labels=byId("labels").checked;
  const boxes=[];
  for(const p of [...points].sort((a,b)=>(a.in?1:0)-(b.in?1:0))) {
    const [x,y]=projected(p.p);
    const active=selected?.id===p.id || selected?.edge?.a===p.id || selected?.edge?.b===p.id ||
      selected?.ids?.has(p.id);
    if(x<0||x>view.w||y<0||y>view.h) continue;
    const radius=p.in?4.1:2.45;
    ctx.beginPath();ctx.arc(x,y,active?radius+2:radius,0,Math.PI*2);
    ctx.fillStyle=p.in?"#ffda83":"#59dccc";ctx.strokeStyle="#101c1d";ctx.lineWidth=1;
    ctx.fill();ctx.stroke();
    if(p.method!=="站牌代碼"){
      ctx.setLineDash([2,2]);ctx.strokeStyle="#dbefef";ctx.beginPath();ctx.arc(x,y,radius+2,0,Math.PI*2);ctx.stroke();ctx.setLineDash([]);
    }
    visiblePoints.push({p,x,y});
  }
  ctx.textAlign="left";ctx.font='12px "Microsoft JhengHei",sans-serif';
  const ranked=[...visiblePoints].sort((a,b)=>(b.p.out+b.p.in)-(a.p.out+a.p.in));
  for(const {p,x,y} of ranked) {
    if(!(selected?.id===p.id||selected?.ids?.has(p.id)||labels||p.out>1300||p.in>2700)) continue;
    const w=ctx.measureText(p.name).width, box=[x+7,y-15,x+w+13,y+1];
    if(box[2]>view.w||box[1]<0||(!labels&&boxes.some(b=>b[0]<box[2]&&b[2]>box[0]&&b[1]<box[3]&&b[3]>box[1]))) continue;
    boxes.push(box);ctx.lineWidth=3;ctx.strokeStyle="#11191c";ctx.fillStyle=p.in?"#ffe7aa":"#d5f1e6";
    ctx.strokeText(p.name,x+9,y-3);ctx.fillText(p.name,x+9,y-3);
  }
  overview();
  byId("north").style.transform=`rotate(${-view.a}rad)`;
  byId("load-status").hidden=true;
}

function segmentDistance(x,y,a,b) {
  const dx=b[0]-a[0],dy=b[1]-a[1], length=dx*dx+dy*dy;
  const t=length?Math.max(0,Math.min(1,((x-a[0])*dx+(y-a[1])*dy)/length)):0;
  return Math.hypot(x-a[0]-t*dx,y-a[1]-t*dy);
}

function find(x,y) {
  let best=8, hit=null;
  for(const {p,x:px,y:py} of visiblePoints){
    const gap=Math.hypot(x-px,y-py);
    if(gap<best){best=gap;hit=p;}
  }
  if(hit) return hit;
  best=5;
  for(const {edge,path} of visibleLines){
    for(let i=1;i<path.length;i++){
      const gap=segmentDistance(x,y,path[i-1],path[i]);
      if(gap<best){best=gap;hit={edge};}
    }
  }
  return hit;
}

function description(obj) {
  if(obj.field){
    return [obj.name, (obj.side==="out"?"上車 ":"下車 ")+format.format(obj.total)+" 人次"+
      " · "+format.format(obj.members.length)+" 個站位"];
  }
  if(obj.edge) {
    const e=obj.edge;
    return [data.nodes[e.a].name+" → "+data.nodes[e.b].name,
      e.r+" · "+format.format(e.n)+(e.g?" 筆候選":" 人次")+" · "+(e.m/1000).toFixed(2)+" km"];
  }
  return [obj.name+" · "+obj.id,
    "上車 "+format.format(obj.out)+" · 下車 "+format.format(obj.in)+
    (obj.method==="站牌代碼"?"":" · "+obj.method+"（"+obj.reference+"）")];
}

function select(obj) {
  selected=obj;
  const detail=byId("detail");
  detail.replaceChildren();
  if(obj){
    const [title,line]=description(obj), heading=document.createElement("strong");
    heading.textContent=title;detail.append(heading,line);
  }else detail.textContent="指向或點選弧線及站點可查看明細。";
  invalidate();
}

function selectMapHit(hit) {
  const edge=hit?.edge;
  select(hit);
  if(!edge) return;
  const routeControl=byId("route");
  const route=edge.r===routeReforms.five.before ? "former-five" : edge.r;
  if(routeControl.value!==route && Array.from(routeControl.options).some(option=>option.value===route)){
    routeControl.value=route;
    resetData(false,true);
  }
  byId("stop").value=stationKey(data.nodes[edge.a].name);
  byId("destination").value=stationKey(data.nodes[edge.b].name);
}

function pan(dx,dy) {
  const u=dx/view.scale, v=-dy/(view.scale*Math.cos(view.pitch));
  const c=Math.cos(view.a),s=Math.sin(view.a);
  view.x-=u*c+v*s; view.y-=-u*s+v*c; invalidate(true);
}

function setCamera(angle, pitch) {
  view.a=angle;
  view.pitch=Math.max(0,Math.min(maximumPitch,pitch));
  invalidate(true);
}

canvas.addEventListener("pointerdown",e=>{
  if(drag || e.button>2) return;
  const rotate=e.shiftKey || e.button===1 || e.button===2;
  if(rotate) e.preventDefault();
  canvas.focus({preventScroll:true});
  drag={x:e.clientX,y:e.clientY,distance:0,rotate};
  canvas.setPointerCapture(e.pointerId);byId("tip").hidden=true;
});
canvas.addEventListener("pointermove",e=>{
  if(drag){
    const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
    drag.distance+=Math.hypot(dx,dy);drag.x=e.clientX;drag.y=e.clientY;
    if(drag.rotate){setCamera(view.a+dx*.006,view.pitch-dy*.006);}else pan(dx,dy);
    return;
  }
  const hit=find(e.offsetX,e.offsetY), tip=byId("tip");
  tip.hidden=!hit;
  if(hit){
    tip.textContent=description(hit).join("\n");
    tip.style.left=Math.max(8,Math.min(e.offsetX+13,view.w-266))+"px";
    tip.style.top=Math.max(10,Math.min(e.offsetY+13,view.h-91))+"px";
  }
});
canvas.addEventListener("pointerup",e=>{if(drag&&!drag.rotate&&drag.distance<5) selectMapHit(find(e.offsetX,e.offsetY));drag=null;});
canvas.addEventListener("pointercancel",()=>{drag=null;});
canvas.addEventListener("lostpointercapture",()=>{drag=null;});
canvas.addEventListener("pointerleave",()=>{byId("tip").hidden=true;});
canvas.addEventListener("contextmenu",e=>e.preventDefault());
canvas.addEventListener("auxclick",e=>{if(e.button===1)e.preventDefault();});
canvas.addEventListener("wheel",e=>{
  e.preventDefault();
  const previous=view.scale;
  view.scale=Math.max(.008,Math.min(1.1,previous*Math.exp(-e.deltaY*.001)));
  const ratio=1-view.scale/previous;
  pan((e.offsetX-view.w*.5)*ratio,(e.offsetY-view.h*.53)*ratio);
},{passive:false});
canvas.addEventListener("keydown",e=>{
  const deltas={ArrowLeft:[32,0],ArrowRight:[-32,0],ArrowUp:[0,32],ArrowDown:[0,-32]};
  if(deltas[e.key]){e.preventDefault();pan(...deltas[e.key]);}
  if(e.key==="+"||e.key==="-"||e.key==="="){view.scale=Math.max(.008,Math.min(1.1,view.scale*(e.key==="-"?.8:1.25)));invalidate(true);}
});
const monthSelect=byId("month");
monthSelect.title="滾輪只切換月份。若要查看全年，請點開清單選擇。";
monthSelect.addEventListener("change",()=>resetData(true,true));
let monthWheelDelta=0, lastMonthWheel=0;
monthSelect.addEventListener("wheel",e=>{
  if(e.ctrlKey || !e.deltaY) return;
  e.preventDefault();
  const now=performance.now();
  const step=Math.sign(e.deltaY);
  if(now-lastMonthWheel>180 || Math.sign(monthWheelDelta)!==step) monthWheelDelta=0;
  lastMonthWheel=now;
  monthWheelDelta+=e.deltaMode===0 ? e.deltaY : step*40;
  if(Math.abs(monthWheelDelta)<40) return;
  monthWheelDelta=0;
  if(monthSelect.options.length<2) return;
  const index=Math.max(1,Math.min(monthSelect.options.length-1,monthSelect.selectedIndex+step));
  if(index!==monthSelect.selectedIndex){
    monthSelect.selectedIndex=index;
    monthSelect.dispatchEvent(new Event("change",{bubbles:true}));
  }
},{passive:false});
byId("route").addEventListener("change",()=>resetData(false));
byId("clear-selection").addEventListener("click",()=>{
  for(const id of ["route","stop","destination"]) byId(id).value="";
  select(null);
  resetData(false,true);
});
byId("min-flow").addEventListener("input",updateFlowThreshold);
const flowSlider=byId("min-flow"), flowButton=byId("flow-value"), flowInput=byId("flow-input");
flowButton.addEventListener("click",()=>{
  flowInput.value=flowSlider.value;
  flowButton.hidden=true;
  flowInput.hidden=false;
  flowInput.focus();
  flowInput.select();
});
function finishFlowEdit(commit, returnFocus=false) {
  if(flowInput.hidden) return;
  const value=flowInput.value.trim();
  if(commit && /^\d+$/.test(value)){
    flowSlider.value=Math.max(Number(flowSlider.min),Math.min(Number(flowSlider.max),Number(value)));
    updateFlowThreshold();
  }
  flowInput.hidden=true;
  flowButton.hidden=false;
  if(returnFocus) flowButton.focus();
}
flowInput.addEventListener("blur",()=>finishFlowEdit(true));
flowInput.addEventListener("keydown",e=>{
  if(e.key!=="Enter" && e.key!=="Escape") return;
  e.preventDefault();
  finishFlowEdit(e.key==="Enter",true);
});
for(const field of ["stop","destination"]){
  byId(field).addEventListener("change",e=>{
    const group=stationGroups[field].get(e.target.value);
    byId(field==="stop"?"destination":"stop").value="";
    if(group){
      const axes=[0,1].map(axis=>group.members.map(p=>p.p[axis]));
      const spans=axes.map(values=>Math.max(...values)-Math.min(...values));
      [view.x,view.y]=axes.map(values=>(Math.max(...values)+Math.min(...values))/2);
      const span=Math.hypot(...spans);
      const maximumScale=span ? Math.min(view.w,view.h)*.55/span : 1.1;
      view.scale=Math.min(maximumScale,Math.max(view.scale,.105));
      byId("view-name").textContent=(field==="stop"?"上車站｜":"下車站｜")+group.name;
      invalidate(true);
    }
    select(group||null);
  });
}
byId("top-view").addEventListener("click",()=>setCamera(0,0));
byId("heatmap-open").addEventListener("click",()=>{
  renderHeatmap();
  byId("heatmap").showModal();
});
byId("labels").addEventListener("change",()=>invalidate());
referencePoints=Object.values(data.nodes);
byId("month").append(...(data.months || []).map(month=>option(month,month.replace("-", " 年 ")+" 月")));
byId("osm-credit").hidden=!data.osm;
resetData(true);
new ResizeObserver(resize).observe(map);
