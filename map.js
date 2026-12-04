
"use strict";
const data = window.busMapData;
const months=data.months||[];
const years=months.flatMap((first,start)=>{
  const end=start+11, last=months[end];
  return first.endsWith("-11") && last?.endsWith("-10") ?
    [{year:last.slice(0,4),first,last,start,end}] : [];
});
const defaultYear=years.find(period=>period.first===data.defaultYearStart) || years.at(-1);
const periods=new Map(months.map((month,index)=>[month,{first:month,last:month,start:index,end:index}]));
for(const period of years) periods.set(period.year,period);
const assigned105=data.assigned105||[];
const byId = id => document.getElementById(id);
const canvas = byId("map"), ctx = canvas.getContext("2d");
const base = document.createElement("canvas"), bg = base.getContext("2d");
const routeCanvas = document.createElement("canvas"), routeContext = routeCanvas.getContext("2d");
const overviewCanvas=document.createElement("canvas"), overviewContext=overviewCanvas.getContext("2d");
const overviewSize={width:145,height:174};
let overviewContent={stops:[],shapes:[]}, overviewDirty=true;
const groundPaths = new WeakMap();
const map = byId("stage"), format = new Intl.NumberFormat("zh-TW");
const palette = [[0,[52,205,232]],[800,[112,230,181]],[3000,[247,221,116]],[9000,[249,151,70]]];
const maximumPitch = 1.45; // A near-horizontal view still needs an invertible ground projection.
const view = {x:-385, y:-45, scale:0, a:0, pitch:0, w:0, h:0, pixel:1};
const routeReforms = {
  three:{month:"2026-03", before:"舊3", after:["103"], label:"舊 3 → 103（3/25）"},
  five:{month:"2026-08", before:"舊5（改制前）", after:["105","25"], label:"舊 5 → 105、25（8/21）"},
};
const secondRouteReform={month:"2026-04", before:"舊2", after:["102"], label:"舊 2 → 102（4/22）"};
const regionTitles=["南臺南副都心","基地與臺南火車站","臺南火車站周邊"];
const regionHashes=["#base","#combined","#rail"];
const baseFlow={initial:50,max:1000};
const regionalFlow={initial:1000,max:5000};
const flowPresets=[10,50,150,1000];
let region=0;
const directionsByRegion=["in",null,"both"];
const baseLinks=data.links.filter(e=>e.g===0);
const regionLinks=[baseLinks,null,data.railLinks||[]];
const baseBoardingExtra=data.baseBoardingExtra||[];
const baseDirectionalLinks={in:subtractLinks(baseLinks,data.baseInternalArrivals||[]),
  out:data.baseBoardings||[],both:mergeLinks([...baseLinks,...baseBoardingExtra])};
const railStationIds=new Set(["rail-north","rail-south","rail-a","rail-b","rail-c","rail-d","rail-9913","rail-9914"]);
const directionUnits={out:"上車人次",both:"公車旅次",in:"下車人次"};
let edges = [], points = [], visibleLines = [], visiblePoints = [], selected = null;
let stationSelection=null;
let boardOnlyGroups=new Map();
let trackedLink=null;
let shownEdges = [];
let stopPatterns=[], routeStopPoints=new Map(), visibleRouteStops=[];
const routeShapes=(data.routeShapes || []).map(route=>({...route,paths:Object.values(route.directions).flat()}));
const regionalRouteShapes=[...routeShapes,...(data.railRouteShapes||[]).map(route=>
  ({...route,paths:Object.values(route.directions).flat()}))];
const routeShapeByName=new Map(regionalRouteShapes.map(shape=>[shape.name,shape]));
const baseOverviewRoutes=[...routeShapes.map(shape=>shape.name),routeReforms.three.before,routeReforms.five.before];
const legacyRouteColors={"舊2":"#dda7f1","舊3":"#f7a7b1",[routeReforms.five.before]:"#f3c693"};
const routeOpacity=.2;
let selectedRouteShape=null;
const stationGroups = {stop:new Map(),destination:new Map()};
const stationFields={stop:{side:"out",prompt:"選擇上車站"},destination:{side:"in",prompt:"選擇下車站"}};
let drag = null, lastFrame = null, baseDirty = true;
const reducedMotion=matchMedia("(prefers-reduced-motion: reduce)");
const compactMap=matchMedia("(max-width: 768px), (pointer: coarse) and (max-height: 500px)");
let cameraMotion=null;
let pinchZoom=null;
const zoomInertiaDuration=420, zoomInertiaDecay=135;
let rotationAnchor=null, secondaryReleaseTime=-Infinity;
const touchContacts=new Map();
const touchLineRadius=14;
let touchTap=null, touchGesture=null, touchFrame=null, lastCanvasTouch=-Infinity;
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
}

function renderStationOptions(field, preferred=byId(field).value) {
  const control=byId(field);
  const groups=stationGroups[field];
  const query=stationKey(byId("station-search").value).toLowerCase();
  const stations=[...groups.values()].filter(station=>station.key===preferred || station.key.toLowerCase().includes(query))
    .sort((a,b)=>a.name.localeCompare(b.name,"zh-Hant"));
  const prompt=stations.length ? stationFields[field].prompt : groups.size ? "找不到相符的站名" : "這條路線無可定位站牌";
  control.replaceChildren(option("",prompt),...stations.map(station=>option(station.key,station.name)));
  if(groups.has(preferred)) control.value=preferred;
  control.disabled=!stations.length;
}

const heatColors=["#26343f","#203d3e","#23594c","#267a5b","#55a976","#a9e59a"];
const heatThresholds=[1,10,100,500,2000];
function heatStation(id) {
  const name=data.nodes[id].name.replaceAll("(","（").replaceAll(")","）");
  return name.startsWith("巴克禮公園") ? "巴克禮公園（長榮酒店）" : name;
}

function renderHeatmap() {
  const route=byId("route").selectedOptions[0];
  const routeName=route.textContent.replace(/（(?:改制前|改制後|票證缺值|無可辨識票證|歸類資料|僅有上車)）| · 無可辨識票證/g, "");
  const titleRoute=/^\d+$/.test(routeName) ? routeName+" 路" : routeName;
  byId("heat-route").textContent=route.value ? titleRoute+"｜" : "";
  const grid=byId("heat-grid");
  grid.replaceChildren();
  byId("heat-meta").textContent=[byId("period-label").textContent,
    ...(!route.value?[route.textContent]:[]),byId("totals").textContent].join(" · ");
  byId("heat-note").textContent="僅計入上下車站均可辨識的票證紀錄。列為上車站，欄為下車站。同名站位合計，列出前 14 個上車站，其餘合併。"+
    (route.value==="105" ? "本表含依指定規則歸入 105 的舊 5 路紀錄。" : "")+"點選單一站對的人次可在地圖定位。";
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
  const rows=shown.map(label=>({label,counts:endNames.map(end=>matrix.get(label).get(end)||0),linkable:true}));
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
  for(const {label,counts,linkable} of rows){
    const row=body.insertRow();
    cell(row,"th",label).scope="row";
    counts.forEach((count,index)=>{
      const bin=heatThresholds.filter(minimum=>count>=minimum).length;
      const node=cell(row,"td",count?format.format(count):"–");
      node.style.backgroundColor=heatColors[bin];
      if(bin>=4) node.style.color="#152821";
      node.title=label+" → "+endNames[index]+"："+format.format(count)+" 人次";
      if(count && linkable){
        const button=document.createElement("button");
        button.type="button";
        button.className="heat-cell-action";
        button.textContent=node.textContent;
        button.setAttribute("aria-label",node.title+"，在地圖上定位");
        button.addEventListener("click",()=>focusHeatPair(label,endNames[index]));
        node.replaceChildren(button);
      }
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

function routePeriod(reform, period) {
  const before = period.first<=reform.month;
  const after = period.last>=reform.month;
  return {before,after, ids:[...(before?[reform.before]:[]),...(after?reform.after:[])]};
}

function linkKey(edge) { return JSON.stringify([edge.r,edge.a,edge.b]); }

function subtractLinks(records, deductions) {
  const overlaps=new Map(deductions.map(edge=>[linkKey(edge),edge]));
  return records.map(edge=>{
    const overlap=overlaps.get(linkKey(edge));
    return overlap ? {...edge,n:edge.n-overlap.n,
      monthly:edge.monthly.map((count,i)=>count-overlap.monthly[i])} : edge;
  }).filter(edge=>edge.n>0 || edge.monthly?.some(count=>count>0));
}

function mergeLinks(records) {
  const groups=new Map();
  for(const edge of records){
    const existing=groups.get(linkKey(edge));
    groups.set(linkKey(edge),existing ? {...edge,n:existing.n+edge.n,
      monthly:edge.monthly.map((count,i)=>count+existing.monthly[i])} : edge);
  }
  return [...groups.values()];
}

function combinedLinks() {
  return mergeLinks([...subtractLinks(baseLinks,data.railOverlap||[]),
    ...subtractLinks(baseBoardingExtra,data.baseBoardRailOverlap||[]),...regionLinks[2]]);
}

function tripScope(direction) {
  const area=region===0 ? "基地" : "火車站周邊";
  return {out:`從${area}站牌上車，前往其他站。`,
    both:`在${area}站牌上車或下車，每趟計一次。`,
    in:`從其他站上車，在${area}站牌下車。`}[direction];
}

function periodCount(monthly=[], period) {
  if(period.start===period.end) return monthly[period.start]||0;
  let count=0;
  for(let index=period.start;index<=period.end;index++) count+=monthly[index]||0;
  return count;
}

function regionalBoardRecords(areas=[[],[]]) {
  return region===1 ? areas.flat() : areas[region===0 ? 0 : 1];
}

function updateBoardOnly(period, route, familyRoutes) {
  boardOnlyGroups=new Map();
  const applies=record=>!route || (familyRoutes || [route]).includes(record.r);
  for(const record of regionalBoardRecords(data.boardOnly).filter(applies)){
    const count=periodCount(record.monthly,period);
    if(!count) continue;
    const key=stationKey(record.name);
    if(!boardOnlyGroups.has(key)) boardOnlyGroups.set(key,{key,name:record.name,count:0,ids:new Set()});
    const group=boardOnlyGroups.get(key);
    group.count+=count;
    for(let index=period.start;index<=period.end;index++){
      for(const id of record.sites?.[index]||[]) group.ids.add(id);
    }
  }
  const items=[...boardOnlyGroups.values()].sort((a,b)=>b.count-a.count || a.name.localeCompare(b.name,"zh-Hant"));
  const total=items.reduce((sum,group)=>sum+group.count,0);
  const boardings=regionalBoardRecords(data.boardTotals).filter(applies)
    .reduce((sum,record)=>sum+periodCount(record.monthly,period),0);
  const share=new Intl.NumberFormat("zh-TW",{style:"percent",maximumFractionDigits:1});
  byId("board-only-total").textContent=total ? `共 ${format.format(total)} 人次`+
    (boardings ? `（占總上車量 ${share.format(total/boardings)}）` : "") : "目前篩選條件下無僅上車紀錄";
  byId("board-only").hidden=region!==1 && !total;
  const details=byId("board-only-details");
  details.hidden=!total;
  if(!total) details.open=false;
  byId("board-only-list").replaceChildren(...items.map(group=>{
    const li=document.createElement("li");
    const text=group.name+" · "+format.format(group.count)+" 人次";
    if(group.ids.size){
      const button=document.createElement("button");
      button.type="button";
      button.dataset.boardStation=group.key;
      button.textContent=text;
      li.append(button);
    }else li.textContent=text+"（站位待確認）";
    return li;
  }));
  return total>0;
}

function updateRailScope(period, route) {
  const scope=byId("rail-scope");
  scope.hidden=false;
  const direction=directionsByRegion[region];
  const stat=monthly=>periodCount(monthly,period);
  byId("source-note").textContent="資料：臺南市公車電子票證 TO1A（2023/11–2026/10）、2026/10/29 公車站牌圖層。"+
    "2026/01 起的原檔未收錄單次刷卡資料，月間涵蓋票制不同。"+(region ?
    "火車站範圍含前站及香格里拉飯店兩側。舊圓環站點為約略位置。" :
    "部分舊代碼按同名或鄰近站位定位。");
  if(route==="105"){
    scope.textContent="105 全線歸類資料。8/21 起舊 5 路紀錄依指定規則歸入 105，原檔標記路線資訊錯誤。";
    return;
  }
  const missing=stat(data.unlocated?.[region]?.[direction || "both"]);
  const unlocated=!route && missing ? " 另有 "+format.format(missing)+" 人次的站位待確認。" : "";
  if(!region){
    scope.textContent=tripScope(direction)+unlocated;
    return;
  }
  const notice=document.createElement("a");
  notice.href=data.railStationNotice; notice.target="_blank"; notice.rel="noopener";
  notice.textContent="3/7 改站公告";
  const dates=period.last<"2026-03" ? "前站採舊北站、舊南站。" :
    period.first>"2026-03" ? "前站採成功路 A、B 與中山路 C、D 站。" : "舊北、南站計至 3/6，3/7 起採 A、B、C、D 站。";
  const overlap=stat(data.deduplicated);
  const coverage=region===2 ? tripScope(direction) : "基地與火車站周邊上下車合計"+
    (!route ? "，已扣除 "+format.format(overlap)+" 重複人次。" : "，同一趟只計一次。");
  scope.replaceChildren(dates+coverage+unlocated+" ",notice);
}

function setRegionCamera() {
  if(!view.w || !view.h) return;
  cancelCameraMotion();
  const [railX,railY]=data.railCenter||[0,0];
  const cameras=[[-385,-45,20500,13200,"計畫區近看"],
    [railX*.6,railY*.6,20500,13200,"兩區總覽"],
    [railX,railY,15400,10500,"臺南火車站近看"]];
  const [x,y,width,height,label]=cameras[region];
  Object.assign(view,{x,y,scale:Math.min(view.w/width,view.h/height),a:0,pitch:0});
  byId("view-name").textContent=label;
  invalidate(true);
}

function setRegion(index, updateUrl=false) {
  if(region!==index){
    region=index;
    if(updateUrl && location.hash!==regionHashes[index]) history.pushState(null,"",regionHashes[index]);
    finishFlowEdit(false);
    const {initial,max}=region ? regionalFlow : baseFlow;
    flowSlider.max=max;
    flowSlider.value=initial;
    flowInput.setAttribute("aria-label",`輸入連線最低人次，1 至 ${format.format(max)}`);
    byId("station-search").value="";
    for(const id of ["route","stop","destination"]) byId(id).value="";
    select(null);
    resetData(true,true);
    setRegionCamera();
  }
  byId("region-heading").textContent=regionTitles[index];
  refreshDirectionButtons();
  document.title=regionTitles[index]+"公車起訖圖";
  for(const button of byId("region-labels").children)
    button.setAttribute("aria-pressed",Number(button.dataset.region)===index);
  syncCompactControls();
}

function updateFlowThreshold() {
  const threshold=Number(byId("min-flow").value);
  const aboveThreshold=edges.filter(edge=>edge.n>=threshold);
  const focused=stationSelection?.links || selected?.heatPair?.links;
  const activeEdge=selected?.edge;
  shownEdges=focused || activeEdge ? edges.filter(edge=>edge.n>=threshold || focused?.has(edge) || edge===activeEdge) : aboveThreshold;
  const included=stationSelection ? "含所選站點連線" : selected?.heatPair ? "含熱圖所選站對" : "含所選連線";
  byId("flow-value").textContent=format.format(threshold)+" 人次";
  byId("flow-value").setAttribute("aria-label","編輯連線最低人次："+threshold);
  byId("mobile-flow-value").textContent=threshold;
  byId("mobile-flow-toggle").setAttribute("aria-label",`連線最低人次 ${threshold}，點按切換至 ${nextFlowPreset(threshold)} 人次`);
  byId("flow-count").textContent=shownEdges.length ?
    "顯示 "+format.format(shownEdges.length)+"／"+format.format(edges.length)+" 條連線"+
      (shownEdges.length>aboveThreshold.length ? `（${included}）` : "") :
    edges.length ? `${format.format(edges.length)} 條連線均低於 ${format.format(threshold)} 人次門檻。` : "此範圍無可辨識連線";
  const lower=byId("lower-flow");
  lower.hidden=!!shownEdges.length || !edges.length;
  if(!lower.hidden){
    const route=byId("route").value;
    lower.textContent=route==="105" ? "顯示全部歸類連線" : route ? "顯示所選路線的全部連線" :
      `降至 ${format.format(edges.at(-1).n)} 人次`;
  }
  syncCompactControls();
  invalidate();
}

function renderRouteStopList() {
  const pattern=stopPatterns[Number(byId("route-stop-pattern").value)];
  const list=byId("route-stop-list");
  list.replaceChildren();
  if(!pattern) return;
  for(const [number,id] of pattern.stops){
    const station=data.routeStopNodes[id];
    const row=document.createElement("li");
    row.value=number;
    if(station.p){
      const button=document.createElement("button");
      button.type="button";
      button.dataset.stopId=id;
      button.textContent=station.name;
      row.append(button);
    }else row.textContent=station.name+"（站位待確認）";
    list.append(row);
  }
}

function updateRouteStops(routes, period) {
  const selectPattern=byId("route-stop-pattern");
  const previous=stopPatterns[Number(selectPattern.value)];
  stopPatterns=routes.flatMap(route=>periodStopPatterns(route,period)
    .map(pattern=>({...pattern,route})));
  const ids=new Set(stopPatterns.flatMap(pattern=>pattern.stops.map(([,id])=>id)));
  routeStopPoints=new Map([...ids].flatMap(id=>{
    const stop=data.routeStopNodes[id];
    return stop.p ? [[id,{...stop,routeStopId:id}]] : [];
  }));
  const details=byId("route-stops");
  details.hidden=!routes.length;
  byId("route-stop-key").hidden=!routeStopPoints.size;
  const text=byId("route-stop-source");
  if(!routes.length){details.open=false;return;}
  const legacy=stopPatterns.some(pattern=>pattern.era);
  const current=stopPatterns.some(pattern=>!pattern.era);
  const unmapped=ids.size-routeStopPoints.size;
  text.textContent=[current?"現行站序採 2026/10/29 路網。":"",
    legacy?"舊線站序來自票證可辨識的停靠紀錄，可能少於完整班表。":"",
    unmapped?`${format.format(unmapped)} 個站牌待確認位置。`:""].filter(Boolean).join("");
  byId("route-stop-summary").textContent=ids.size ? `沿途站牌（${format.format(ids.size)} 個站牌）` : "沿途站牌";
  selectPattern.replaceChildren(...(stopPatterns.length ? stopPatterns.map((pattern,index)=>option(index,
    routes.length>1 && !pattern.era ? `${pattern.route}｜${pattern.label}` : pattern.label)) : [option("","本期無可辨識站序")]));
  selectPattern.disabled=!stopPatterns.length;
  const match=stopPatterns.findIndex(pattern=>pattern.route===previous?.route && pattern.label===previous.label);
  if(match>=0) selectPattern.value=match;
  renderRouteStopList();
}

function periodStopPatterns(route, period) {
  return (data.routeStopPatterns?.[route]||[]).filter(pattern=>
    !pattern.era || (pattern.era==="before" ? period.first<="2026-03" : period.last>="2026-03"));
}

function routeAvailableDuring(route,period) {
  if(route==="107") return period.last>="2026-03";
  if(route==="舊1") return period.first<="2025-08";
  if(route==="101") return period.last>="2025-08";
  return true;
}

function resetData(rebuildRoutes, preserveView=false) {
  cancelCameraMotion();
  const previousSelection = preserveView ? selected : null;
  const previousLink = preserveView ? trackedLink : null;
  const direction=directionsByRegion[region];
  const regionalRecords = regionLinks[region] || (regionLinks[region]=combinedLinks());
  const records = region===0 ? baseDirectionalLinks[direction] : region===2 && direction!=="both" ? regionalRecords.filter(({a,b})=>
    direction==="out" ? railStationIds.has(a) && !railStationIds.has(b) :
      !railStationIds.has(a) && railStationIds.has(b)) : regionalRecords;
  const period=periods.get(byId("month").value) || defaultYear;
  syncMobileMonth(period);
  const three=routePeriod(routeReforms.three,period);
  const five=routePeriod(routeReforms.five,period);
  const two=routePeriod(secondRouteReform,period);
  const countFor=edge=>periodCount(edge.monthly,period);
  const availableRoutes=new Set(records.filter(e=>countFor(e)>0).map(e=>e.r));
  const availableBoardRoutes=new Set(regionalBoardRecords(data.boardOnly).filter(e=>periodCount(e.monthly,period)>0).map(e=>e.r));
  const hasAssigned105=assigned105.some(e=>countFor(e)>0);
  byId("period-label").textContent=period.year ? `${period.first.replace("-","/")}/01 – ${period.last.replace("-","/")}/31` :
    period.first.replace("-"," 年 ")+" 月";
  if (rebuildRoutes) {
    const control=byId("route");
    const previous=preserveView ? control.value : "";
    const routes = [...new Set([...records.map(e=>e.r),...(region ? data.railRouteNames : [])])]
      .sort((a,b)=>a.localeCompare(b,"zh-Hant",{numeric:true}));
    const groupedRoutes=new Set(["102","舊2","103","舊3",routeReforms.five.before,...routeReforms.five.after]);
    const otherRoutes=routes.filter(r=>!groupedRoutes.has(r) && routeAvailableDuring(r,period));
    const routeOption=r=>option(r,availableRoutes.has(r) ? r : availableBoardRoutes.has(r) ? r+"（僅有上車）" :
      region ? r+"（無可辨識票證）" : r);
    const reformOptions=[
      ...(region ? [option("102",two.before && two.after ? "舊 2 路／102 路" : two.before ?
        "舊 2 路（改制前）" : "102 路（改制後）"+(availableRoutes.has("102")?"":" · 無可辨識票證"))] : []),
      option("103",three.before && three.after ? "舊 3 路／103 路" : three.before ?
        "舊 3 路（改制前）" : "103 路（改制後）"),
      option("former-five",five.before && five.after ? "舊 5 路／105、25 路" : five.before ?
        "舊 5 路（改制前）" : "105、25 路（改制後）"),
      ...(five.after?routeReforms.five.after.map(r=>option(r,r==="105" && hasAssigned105 ? "105（歸類資料）" :
        availableRoutes.has(r) ? r : r+"（票證缺值）")):[]),
    ];
    control.replaceChildren(option("", "全部路線"), ...reformOptions, ...otherRoutes.map(routeOption));
    const next=!five.after && routeReforms.five.after.includes(previous) ? "former-five" : previous;
    if(Array.from(control.options).some(item=>item.value===next)) control.value=next;
  }
  const route = byId("route").value;
  selectedRouteShape=(route!=="103" || three.after) && (route!=="102" || two.after) ?
    (region ? regionalRouteShapes : routeShapes).find(shape=>shape.name===route) || null : null;
  byId("route-key").hidden=!selectedRouteShape;
  if(selectedRouteShape){
    byId("route-swatch").style.setProperty("--route-color",selectedRouteShape.color);
    byId("route-swatch").style.opacity=routeOpacity;
    byId("route-key-label").textContent=selectedRouteShape.name+" 現行路線 · "+format.format(routeOpacity*100)+"% 不透明度";
    byId("route-key").title=data.routeShapesSource;
  }
  const familyRoutes = route==="103" ? three.ids : route==="former-five" ? five.ids : route==="102" ? two.ids : null;
  updateRouteStops(route ? familyRoutes || [route] : [], period);
  const applicable = new Set([...three.ids,...five.ids,...two.ids]);
  const reformIds = new Set([...Object.values(routeReforms),secondRouteReform].flatMap(r=>[r.before,...r.after]));
  const routeRecords = (route==="105" ? [...records,...assigned105] : records).filter(e=>(!reformIds.has(e.r) || applicable.has(e.r)) &&
    (!route || (familyRoutes ? familyRoutes.includes(e.r) : e.r===route)));
  edges = routeRecords.filter(e=>countFor(e)>0).map(e=>({...e,n:countFor(e)})).sort((a,b)=>a.n-b.n);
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
  const hasBoardOnly=updateBoardOnly(period,route,familyRoutes);
  const overviewRoutes=route ? familyRoutes || [route] : [
    ...(region!==2 ? baseOverviewRoutes : []),...(region ? data.railRouteNames || [] : []),...availableRoutes
  ].filter(name=>(!reformIds.has(name) || applicable.has(name)) && routeAvailableDuring(name,period));
  updateOverview(overviewRoutes,period);
  const lacksOldThree = !region && three.before && (!route || route==="103") && !availableRoutes.has("舊3");
  const lacksNewFive = five.after && (!route || route==="former-five" || routeReforms.five.after.includes(route));
  const missing=!edges.length && Boolean(route);
  const otherDirection=direction==="in" ? "out" : "in";
  const otherDirectionCount=missing && !region && direction!=="both" ? baseDirectionalLinks[otherDirection]
    .filter(edge=>(familyRoutes || [route]).includes(edge.r)).reduce((sum,edge)=>sum+countFor(edge),0) : 0;
  const notices=[];
  if(lacksOldThree) notices.push("舊 3 缺可辨識的計畫區票證");
  if(lacksNewFive){
    const missingCodes=routeReforms.five.after.filter(r=>!availableRoutes.has(r) && !(r==="105" && hasAssigned105) &&
      (!route || route==="former-five" || route===r));
    if(missingCodes.length) notices.push(missingCodes.join("、")+" 無可辨識票證");
    if(hasAssigned105 && route!=="105") notices.push("105 歸類資料可從路線清單查看");
  }
  const reformStatus=byId("reform-status");
  reformStatus.textContent=
    [region && two.before && two.after && (!route || route==="102") ? secondRouteReform.label : "",
     three.before && three.after ? routeReforms.three.label : "",
     five.before && five.after ? routeReforms.five.label : "",...notices].filter(Boolean).join("。");
  reformStatus.hidden=!reformStatus.textContent;
  const emptyTotal=otherDirectionCount ? "本方向無可辨識起訖" : hasBoardOnly ? "起訖資料缺值" : "票證資料缺值";
  byId("totals").textContent=missing ? emptyTotal :
    format.format(total)+" "+(route==="105" ? "歸類人次" : directionUnits[direction] || "公車旅次");
  byId("summary").textContent = edges.length ? format.format(starts.size) + " 個上車站牌・" +
    format.format(ends.size) + " 個下車站牌・" + format.format(unique(edges.map(e=>e.a+"/"+e.b))) + " 組起訖" :
    otherDirectionCount ? `本期有 ${format.format(otherDirectionCount)} ${directionUnits[otherDirection]}，可切換至「${otherDirection==="out" ? "上車" : "下車"}」查看。` :
    hasBoardOnly ? "本期間有上車資料，下車端缺資料。" : "本期間無可辨識的公車起訖紀錄";
  updateRailScope(period,route);
  for(const [field,{side}] of Object.entries(stationFields)){
    groupStations(field,side);
    renderStationOptions(field,preserveView ? byId(field).value : "");
  }
  let matched = null;
  const link=previousLink ? resolveTrackedLink(previousLink,period) : null;
  if(link){
    if(link.edge) matched={edge:link.edge};
  }else if(previousSelection?.boardingOnly){
    matched=boardingSelection(boardOnlyGroups.get(previousSelection.key));
  }else if(previousSelection?.field){
    matched=stationGroups[previousSelection.field].get(previousSelection.key) || null;
  }else if(previousSelection?.routeStopId){
    matched=routeStopPoints.get(previousSelection.routeStopId) || null;
  }else if(previousSelection?.id){
    matched=points.find(point=>point.id===previousSelection.id) ||
      points.find(point=>nearbySameStation(point,previousSelection)) || null;
  }
  byId("tip").hidden=true;
  select(matched,Boolean(link));
  if(link) showMobileLink(link.edge || {r:link.route,n:0,m:0});
  if(!preserveView) fit();
}

function fit() {
  if(!view.w || !view.h) return;
  if(region && !points.length && !routeStopPoints.size){setRegionCamera();return;}
  const within = points.filter(p=>Math.hypot(...p.p)<13200);
  const fitted = routeStopPoints.size ? [...routeStopPoints.values()] :
    within.length ? within : points.length ? points : referencePoints;
  fitPoints(fitted,"市區近看");
}

function fitPoints(fitted, label) {
  cancelCameraMotion();
  const xs = fitted.map(p=>p.p[0]), ys = fitted.map(p=>p.p[1]);
  view.x = (Math.min(...xs)+Math.max(...xs))/2;
  view.y = (Math.min(...ys)+Math.max(...ys))/2;
  view.scale = 1;
  const screen = fitted.map(p=>projected(p.p));
  const spread = [[0,view.w],[1,view.h]].map(([i,size])=>
    Math.max(...screen.map(p=>Math.abs(p[i]-(i===0?view.w*.5:view.h*.53))))/view.scale/size);
  view.scale = Math.min(0.28, 0.39 / Math.max(...spread,0.000001));
  byId("view-name").textContent=label;
  invalidate(true);
}

function resize() {
  const r = map.getBoundingClientRect();
  if(view.w!==r.width || view.h!==r.height) cancelCameraMotion();
  view.w=r.width; view.h=r.height; view.pixel=Math.min(window.devicePixelRatio||1,2);
  if(!view.scale && view.w && view.h) setRegionCamera();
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
  if(region!==2) strokes(data.area,"#9cf2db9e",1.4,[5,3]);
  bg.restore();
  if(!data.osm){
    bg.fillStyle="#a7bbb78c"; bg.font='13px "Microsoft JhengHei",sans-serif'; bg.textAlign="center";
    for(const [name,p] of data.districtNames) bg.fillText(name,...projected(p));
  }
  bg.fillStyle="#b2dad0"; bg.font='12px "Microsoft JhengHei",sans-serif';bg.textAlign="center";
  if(region!==2){
    const site=projected([0,0]);
    bg.fillText("計畫區",site[0],site[1]+19);
  }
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

function updateOverview(routes,period) {
  const names=[...new Set(routes)];
  const stopLocations=new Map();
  function addStop(position, activity=0){
    if(!position) return;
    const key=position.join(",");
    const previous=stopLocations.get(key);
    if(!previous || activity>previous.activity) stopLocations.set(key,{position,activity});
  }
  for(const name of names){
    for(const pattern of periodStopPatterns(name,period)){
      for(const [,id] of pattern.stops) addStop(data.routeStopNodes[id]?.p);
    }
  }
  for(const group of boardOnlyGroups.values()){
    for(const id of group.ids) addStop(data.nodes[id]?.p,1);
  }
  for(const point of points) addStop(point.p,point.in ? 2 : 1);
  overviewContent={stops:[...stopLocations.values()].sort((a,b)=>a.activity-b.activity),
    shapes:names.map(name=>stationRouteShape(name,period)).filter(Boolean)};
  overviewDirty=true;
}

function renderOverview() {
  const {width,height}=overviewSize;
  overviewCanvas.width=Math.round(width*view.pixel);
  overviewCanvas.height=Math.round(height*view.pixel);
  const mini=overviewContext;
  mini.setTransform(overviewCanvas.width/width,0,0,overviewCanvas.height/height,0,0);
  const {stops,shapes}=overviewContent;
  let xmin=Infinity,xmax=-Infinity,ymin=Infinity,ymax=-Infinity;
  function extend(x,y){
    xmin=Math.min(xmin,x);xmax=Math.max(xmax,x);
    ymin=Math.min(ymin,y);ymax=Math.max(ymax,y);
  }
  for(const {position} of stops) extend(...position);
  for(const {paths} of shapes){
    for(const path of paths) for(let index=0;index<path.length;index+=2) extend(path[index],path[index+1]);
  }
  const scale=Math.min((width-26)/Math.max(100,xmax-xmin),(height-57)/Math.max(100,ymax-ymin));
  const x0=width/2-(xmin+xmax)/2*scale,y0=(height+5)/2+(ymin+ymax)/2*scale;
  const matrix=new DOMMatrix([scale,0,0,-scale,x0,y0]);
  function trace(paths){
    const path=new Path2D();
    path.addPath(groundPath(paths),matrix);
    mini.stroke(path);
  }
  mini.fillStyle="#10191def";mini.strokeStyle="#4e6869";mini.lineWidth=1;
  mini.beginPath();mini.roundRect(.5,.5,width-1,height-1,9);mini.fill();mini.stroke();
  mini.save();mini.beginPath();mini.rect(8,25,width-16,height-49);mini.clip();
  mini.strokeStyle="#395356";mini.lineWidth=.5;
  trace(data.districts);
  mini.lineCap="round";mini.lineJoin="round";
  mini.globalAlpha=.78;mini.lineWidth=1.05;
  for(const shape of shapes){
    mini.strokeStyle=shape.color;
    mini.setLineDash(shape.approximate ? [3,2] : []);
    trace(shape.paths);
  }
  mini.globalAlpha=1;
  mini.strokeStyle="#10191d";mini.lineWidth=.55;
  for(const {position:[x,y],activity} of stops){
    mini.fillStyle=activity===2 ? "#ffda83" : activity===1 ? "#66ded2" : "#a1afb2";
    mini.beginPath();mini.arc(x0+x*scale,y0-y*scale,activity ? 1.4 : stops.length>500 ? .9 : 1.25,0,Math.PI*2);
    mini.fill();mini.stroke();
  }
  mini.restore();
  mini.font='12px "Microsoft JhengHei",sans-serif';mini.fillStyle="#c3dad7";
  mini.fillText("全部站牌位置",12,18);
  mini.font='10px "Microsoft JhengHei",sans-serif';mini.fillStyle="#a1afb2";
  mini.fillText("灰點 · 本期無搭乘紀錄",12,height-8);
  if(shapes.length===1){
    mini.textAlign="right";mini.fillStyle=shapes[0].color;
    mini.fillText(routeDisplayName(shapes[0].name),width-11,18,48);
  }
  overviewDirty=false;
}

function overview() {
  if(view.w<510 || view.h<420 || (!overviewContent.stops.length && !overviewContent.shapes.length)) return;
  const {width,height}=overviewSize;
  if(overviewDirty || overviewCanvas.width!==Math.round(width*view.pixel)) renderOverview();
  ctx.drawImage(overviewCanvas,view.w-width-21,view.h-height-42,width,height);
}

function drawRouteShapes(){
  const shapes=stationSelection?.links.size ? stationSelection.shapes : selectedRouteShape ? [selectedRouteShape] : [];
  if(!shapes.length) return;
  if(routeCanvas.width!==canvas.width || routeCanvas.height!==canvas.height){
    routeCanvas.width=canvas.width;
    routeCanvas.height=canvas.height;
  }
  routeContext.setTransform(view.pixel,0,0,view.pixel,0,0);
  routeContext.clearRect(0,0,view.w+1,view.h+1);
  routeContext.lineCap="round";
  routeContext.lineJoin="round";
  const matrix=new DOMMatrix(groundTransform(1));
  for(const shape of shapes){
    const path=new Path2D();
    path.addPath(groundPath(shape.paths),matrix);
    routeContext.setLineDash(shape.approximate ? [9,6] : []);
    routeContext.lineWidth=8.5;
    routeContext.strokeStyle="#10171d";
    routeContext.stroke(path);
    routeContext.lineWidth=5.8;
    routeContext.strokeStyle=shape.color;
    routeContext.stroke(path);
  }
  routeContext.setLineDash([]);
  ctx.save();
  ctx.globalAlpha=routeOpacity;
  ctx.drawImage(routeCanvas,0,0,view.w,view.h);
  ctx.restore();
}

function draw(time) {
  lastFrame=null;
  if(cameraMotion){advanceCameraMotion(time);baseDirty=true;}
  if(baseDirty){drawBase();baseDirty=false;}
  ctx.drawImage(base,0,0,view.w,view.h);
  ctx.lineCap="round"; ctx.lineJoin="round";
  visibleLines=[]; visiblePoints=[];
  if(stationSelection?.links.size) drawRouteShapes();
  for(const edge of shownEdges) {
    const path=arc(edge);
    const active=selected?.edge===edge || stationSelection?.links.has(edge) || selected?.heatPair?.links.has(edge);
    const alpha=selected?(active ? .97 : .14):Math.min(.67,.29+Math.log10(edge.n+1)*.10);
    const width=(active?1.5:0)+.85+Math.log10(edge.n+1)*.62;
    ctx.lineWidth=width;
    path.slice(1).forEach((p,i)=>{
      ctx.strokeStyle=color(edge.m*(i+.5)/(path.length-1),alpha);
      ctx.beginPath();ctx.moveTo(...path[i]);ctx.lineTo(...p);ctx.stroke();
    });
    visibleLines.push({edge,path});
  }
  if(!stationSelection?.links.size) drawRouteShapes();
  visibleRouteStops=[];
  for(const station of routeStopPoints.values()){
    const [x,y]=projected(station.p);
    if(x<0 || x>view.w || y<0 || y>view.h) continue;
    const active=selected?.routeStopId===station.routeStopId;
    ctx.beginPath();ctx.arc(x,y,active?5.5:3.2,0,Math.PI*2);
    ctx.fillStyle=active?"#e9dcff":"#3e3652";ctx.strokeStyle="#d5c4fa";ctx.lineWidth=1.25;
    ctx.fill();ctx.stroke();
    visibleRouteStops.push({station,x,y});
  }
  const labels=byId("labels").checked;
  const boxes=[];
  const compact=compactMap.matches;
  const compactStopRadius=1.2+2*Math.min(1,view.scale/.16);
  for(const p of [...points].sort((a,b)=>(a.in?1:0)-(b.in?1:0))) {
    const [x,y]=projected(p.p);
    const active=stationSelection?.ids.has(p.id) || selected?.edge?.a===p.id || selected?.edge?.b===p.id ||
      selected?.heatPair?.ids.has(p.id);
    if(x<0||x>view.w||y<0||y>view.h) continue;
    const radius=compact ? compactStopRadius : p.in ? 4.1 : 2.45;
    const markerRadius=active ? Math.max(4.1,radius+2) : radius;
    ctx.beginPath();ctx.arc(x,y,markerRadius,0,Math.PI*2);
    ctx.fillStyle=p.in?"#ffda83":"#59dccc";ctx.strokeStyle="#101c1d";ctx.lineWidth=compact ? .7 : 1;
    ctx.fill();ctx.stroke();
    if(p.method!=="站牌代碼"){
      const ringRadius=compact ? markerRadius+.8 : radius+2;
      ctx.setLineDash([2,2]);ctx.strokeStyle="#dbefef";ctx.beginPath();ctx.arc(x,y,ringRadius,0,Math.PI*2);ctx.stroke();ctx.setLineDash([]);
    }
    visiblePoints.push({p,x,y});
  }
  if(selected?.boardingOnly){
    for(const pin of selected.ids){
      const [x,y]=projected(data.nodes[pin].p);
      ctx.beginPath();ctx.arc(x,y,8,0,Math.PI*2);
      ctx.fillStyle="#e2a44840";ctx.strokeStyle="#ffe5ab";ctx.lineWidth=2;
      ctx.fill();ctx.stroke();
    }
  }
  ctx.textAlign="left";ctx.font='12px "Microsoft JhengHei",sans-serif';
  const hubPoint=p=>region && railStationIds.has(p.id);
  const ranked=[...visiblePoints].sort((a,b)=>Number(Boolean(hubPoint(b.p)))-Number(Boolean(hubPoint(a.p))) ||
    (b.p.out+b.p.in)-(a.p.out+a.p.in));
  for(const {p,x,y} of ranked) {
    if(!(hubPoint(p)||stationSelection?.ids.has(p.id)||selected?.heatPair?.ids.has(p.id)||
      labels||p.out>1300||p.in>2700)) continue;
    const w=ctx.measureText(p.name).width, box=[x+7,y-15,x+w+13,y+1];
    if(box[2]>view.w||box[1]<0||(!labels&&boxes.some(b=>b[0]<box[2]&&b[2]>box[0]&&b[1]<box[3]&&b[3]>box[1]))) continue;
    boxes.push(box);ctx.lineWidth=3;ctx.strokeStyle="#11191c";ctx.fillStyle=p.in?"#ffe7aa":"#d5f1e6";
    ctx.strokeText(p.name,x+9,y-3);ctx.fillText(p.name,x+9,y-3);
  }
  overview();
  byId("north-arrow").style.transform=`rotate(${-view.a}rad)`;
  const mobileTilt=byId("mobile-tilt");
  const tilted=view.pitch>.01;
  if(mobileTilt.getAttribute("aria-pressed")!==String(tilted)){
    mobileTilt.setAttribute("aria-pressed",tilted);
    mobileTilt.textContent=tilted ? "2D" : "3D";
    mobileTilt.title=tilted ? "切換俯視" : "切換 3D 傾角";
  }
  byId("load-status").hidden=true;
  if(cameraMotion) invalidate(true);
}

function segmentDistance(x,y,a,b) {
  const dx=b[0]-a[0],dy=b[1]-a[1], length=dx*dx+dy*dy;
  const t=length?Math.max(0,Math.min(1,((x-a[0])*dx+(y-a[1])*dy)/length)):0;
  return Math.hypot(x-a[0]-t*dx,y-a[1]-t*dy);
}

function find(x,y,lineRadius=5) {
  let best=8, hit=null;
  for(const {p,x:px,y:py} of visiblePoints){
    const gap=Math.hypot(x-px,y-py);
    if(gap<best){best=gap;hit=p;}
  }
  if(hit) return hit;
  best=5;
  for(const {station,x:px,y:py} of visibleRouteStops){
    const gap=Math.hypot(x-px,y-py);
    if(gap<best){best=gap;hit=station;}
  }
  if(hit) return hit;
  best=lineRadius;
  for(const {edge,path} of visibleLines){
    for(let i=1;i<path.length;i++){
      const gap=segmentDistance(x,y,path[i-1],path[i]);
      if(gap<best){best=gap;hit={edge};}
    }
  }
  return hit;
}

function description(obj) {
  if(obj.boardingOnly) return [obj.name,`${format.format(obj.count)} 人次未記錄下車站`];
  if(obj.heatPair){
    const {start,end,count,links}=obj.heatPair;
    return [start+" → "+end,format.format(count)+" 人次 · "+format.format(links.size)+" 條連線"];
  }
  if(obj.routeStopId){
    const routes=[...new Set(stopPatterns.filter(pattern=>pattern.stops.some(([,id])=>id===obj.routeStopId))
      .map(pattern=>pattern.route))];
    return [obj.name, "沿途站牌 · "+routes.join("、")];
  }
  if(obj.field){
    return [obj.name, (obj.side==="out"?"上車 ":"下車 ")+format.format(obj.total)+" 人次"+
      " · "+format.format(obj.members.length)+" 個站位"];
  }
  if(obj.edge) {
    const e=obj.edge;
    return [data.nodes[e.a].name+" → "+data.nodes[e.b].name,
      e.r+" · "+format.format(e.n)+(e.g?" 歸類人次":" 人次")+" · "+(e.m/1000).toFixed(2)+" km"];
  }
  return [obj.name+" · "+obj.id,
    "上車 "+format.format(obj.out)+" · 下車 "+format.format(obj.in)+
    (obj.method==="站牌代碼"?"":" · "+obj.method+"（"+obj.reference+"）")];
}

function routeDisplayName(route) {
  const name=route.replace(/（改制前）$/,"").replace(/^舊\s*(\d+)$/,"舊 $1");
  return /^(?:舊 )?\d+(?:、\d+)*$/.test(name) ? name+" 路" : name;
}

function stationNames(station) {
  return [station.name,station.reference].filter(Boolean).map(stationKey);
}

function nearbySameStation(a,b) {
  return Math.hypot(a.p[0]-b.p[0],a.p[1]-b.p[1])<=120 &&
    stationNames(a).some(name=>stationNames(b).includes(name));
}

function sameLinkStop(first,second) {
  return first===second || nearbySameStation(data.nodes[first],data.nodes[second]);
}

function stationRouteShape(name,period) {
  if(routeShapeByName.has(name)) return routeShapeByName.get(name);
  if(!legacyRouteColors[name]) return null;
  const paths=[];
  for(const pattern of periodStopPatterns(name,period)){
    let path=[];
    for(const [,id] of pattern.stops){
      const point=data.routeStopNodes[id].p;
      if(point) path.push(...point);
      else {
        if(path.length>=4) paths.push(path);
        path=[];
      }
    }
    if(path.length>=4) paths.push(path);
  }
  return paths.length ? {name,paths,color:legacyRouteColors[name],approximate:true} : null;
}

function stationFocus(obj) {
  if(!obj?.id && !obj?.field && !obj?.routeStopId) return null;
  const ids=obj.ids || new Set(obj.routeStopId ? points.filter(point=>
    point.id===obj.routeStopId || nearbySameStation(point,obj)).map(point=>point.id) : [obj.id]);
  const links=new Set(edges.filter(edge=>obj.side==="out" ? ids.has(edge.a) : obj.side==="in" ? ids.has(edge.b) :
    ids.has(edge.a) || ids.has(edge.b)));
  const names=[...new Set([...links].map(edge=>edge.r))].sort((a,b)=>a.localeCompare(b,"zh-Hant",{numeric:true}));
  const period=periods.get(monthSelect.value) || defaultYear;
  const shapes=names.map(name=>stationRouteShape(name,period)).filter(Boolean);
  return {ids,links,names,shapes};
}

function renderStationRoutes() {
  const legend=byId("station-route-key");
  legend.hidden=!stationSelection?.names.length;
  byId("route-key").hidden=Boolean(stationSelection?.links.size) || !selectedRouteShape;
  legend.replaceChildren();
  if(legend.hidden) return;
  for(const name of stationSelection.names){
    const shape=stationSelection.shapes.find(item=>item.name===name);
    const entry=document.createElement("li");
    if(shape){
      const swatch=document.createElement("i");
      swatch.className="route-swatch";
      swatch.style.setProperty("--route-color",shape.color);
      swatch.style.opacity=routeOpacity;
      swatch.setAttribute("aria-hidden","true");
      entry.append(swatch);
    }
    entry.append(routeDisplayName(name)+(shape ? shape.approximate ? "（舊線站序示意）" : "" : "（線形缺資料）"));
    legend.append(entry);
  }
}

function resolveTrackedLink(link, period) {
  const reform=[secondRouteReform,...Object.values(routeReforms)].find(entry=>
    entry.before===link.r || entry.after.includes(link.r));
  const routes=reform ? routePeriod(reform,period).ids : [link.r];
  const matches=edges.filter(edge=>routes.includes(edge.r) && sameLinkStop(edge.a,link.a) && sameLinkStop(edge.b,link.b));
  const edge=matches.find(item=>item.a===link.a && item.b===link.b && item.r===link.r) ||
    matches.findLast(item=>item.r===link.r) || matches.at(-1);
  if(edge || routes.includes(link.r)) return {edge,route:link.r};
  if(routes.length===1) return {route:routes[0]};
  // When one old route was split, use known stop coverage to disambiguate its successors.
  const stops=[data.nodes[link.a],data.nodes[link.b]];
  const score=id=>{
    const ids=new Set((data.routeStopPatterns?.[id]||[]).flatMap(pattern=>pattern.stops.map(([,stop])=>stop)));
    const served=[...ids].map(stop=>data.routeStopNodes[stop]);
    return stops.filter(stop=>served.some(candidate=>stationNames(stop).includes(stationKey(candidate.name)))).length;
  };
  const scores=routes.map(route=>({route,score:score(route)}));
  const best=Math.max(...scores.map(item=>item.score));
  return {route:scores.filter(item=>item.score===best).map(item=>item.route).join("、")};
}

function showMobileLink(edge) {
  byId("mobile-link-info").hidden=!edge;
  if(!edge) return;
  byId("mobile-link-route").textContent=routeDisplayName(edge.r);
  byId("mobile-link-trips").textContent=format.format(edge.n)+(edge.g?" 歸類人次":" 人次");
  byId("mobile-link-distance").textContent=(edge.m ? (edge.m/1000).toFixed(2) : "0")+" km";
}

function select(obj, keepLink=false) {
  selected=obj;
  stationSelection=stationFocus(obj);
  renderStationRoutes();
  const detail=byId("detail");
  detail.replaceChildren();
  if(obj){
    const [title,line]=description(obj), heading=document.createElement("strong");
    heading.textContent=title;detail.append(heading,line);
    if(stationSelection && !obj.boardingOnly){
      const summary=document.createElement("div");
      summary.textContent=stationSelection.links.size ?
        `${format.format(stationSelection.links.size)} 條連線 · ${format.format(stationSelection.names.length)} 條路線` :
        "目前篩選範圍內無站間連線";
      detail.append(summary);
    }
    byId("mobile-panel-title").textContent=title;
  }else detail.textContent="指向或點選弧線及站點可查看明細。";
  if(!obj) byId("mobile-panel-title").textContent=regionTitles[region];
  if(!keepLink){
    trackedLink=obj?.edge || null;
    showMobileLink(trackedLink);
  }
  updateFlowThreshold();
}

function boardingSelection(group) {
  return group?.ids.size ? {...group,boardingOnly:true,side:"out"} : null;
}

function focusHeatPair(start, end) {
  const matching=edges.filter(edge=>heatStation(edge.a)===start && heatStation(edge.b)===end);
  if(!matching.length) return;
  const ids=new Set(matching.flatMap(edge=>[edge.a,edge.b]));
  const count=matching.reduce((sum,edge)=>sum+edge.n,0);
  select({heatPair:{start,end,count,ids,links:new Set(matching)}});
  const representative=matching.at(-1);
  renderStationOptions("stop",stationKey(data.nodes[representative.a].name));
  renderStationOptions("destination",stationKey(data.nodes[representative.b].name));
  syncCompactControls();
  fitPoints([...ids].map(id=>data.nodes[id]),"熱圖站對｜"+start+" → "+end);
  byId("heatmap").close();
  if(byId("mobile-panel-toggle").offsetWidth) setMobilePanel(false);
  if(map.getBoundingClientRect().top<0) map.scrollIntoView({block:"start"});
  canvas.focus({preventScroll:true});
}

function selectMapHit(hit) {
  const edge=hit?.edge;
  select(hit);
  if(!edge) return;
  const routeControl=byId("route");
  const route={"舊2":"102","舊3":"103",[routeReforms.five.before]:"former-five"}[edge.r] || edge.r;
  if(routeControl.value!==route && Array.from(routeControl.options).some(option=>option.value===route)){
    routeControl.value=route;
    resetData(false,true);
  }
  renderStationOptions("stop",stationKey(data.nodes[edge.a].name));
  renderStationOptions("destination",stationKey(data.nodes[edge.b].name));
  syncCompactControls();
}

function translateView(dx,dy) {
  const u=dx/view.scale, v=-dy/(view.scale*Math.cos(view.pitch));
  const c=Math.cos(view.a),s=Math.sin(view.a);
  view.x-=u*c+v*s; view.y-=-u*s+v*c;
}

function pan(dx,dy) {
  cancelCameraMotion();
  translateView(dx,dy);
  invalidate(true);
}

function setCamera(angle, pitch) {
  cancelCameraMotion();
  view.a=angle;
  view.pitch=Math.max(0,Math.min(maximumPitch,pitch));
  invalidate(true);
}

function boundedScale(scale) { return Math.max(.008,Math.min(1.1,scale)); }

function anchorTransform(point, scale, angle=view.a) {
  if(!view.scale) return;
  const u=(point.x-view.w*.5)/view.scale;
  const v=-(point.y-view.h*.53)/(view.scale*Math.cos(view.pitch));
  const c=Math.cos(view.a),s=Math.sin(view.a);
  const anchor=[view.x+u*c+v*s,view.y-u*s+v*c];
  view.scale=scale;
  view.a=angle;
  const [x,y]=projected(anchor);
  translateView(point.x-x,point.y-y);
}

function transformAt(point, ratio=1, turn=0) {
  anchorTransform(point,boundedScale(view.scale*ratio),view.a+turn);
  invalidate(true);
}

function cancelCameraMotion() {
  cameraMotion=null;
  pinchZoom=null;
}

function finishPinchZoom() {
  const gesture=pinchZoom;
  if(!gesture) return;
  pinchZoom=null;
  const idle=performance.now()-gesture.time;
  if(reducedMotion.matches || idle>155) return;
  const velocity=gesture.velocity*Math.exp(-idle/110);
  if(Math.abs(velocity)<.00022) return;
  // Bound the residual zoom of a fast flick while preserving the speed of the input itself.
  const capped=Math.sign(velocity)*Math.min(Math.abs(velocity),.32/zoomInertiaDecay);
  cameraMotion={kind:"inertia",point:gesture.point,velocity:capped,start:performance.now(),elapsed:0};
  invalidate(true);
}

function applyPinchZoom(point, ratio, turn=0) {
  if(!view.scale) return;
  cameraMotion=null;
  const before=view.scale;
  transformAt(point,ratio,turn);
  const distance=Math.log(view.scale/before);
  if(reducedMotion.matches || !distance){pinchZoom=null;return;}
  const time=performance.now();
  const age=time-(pinchZoom?.time ?? -Infinity);
  const previous=age<=145 ? pinchZoom : null;
  const speed=distance/(previous ? Math.max(8,age) : 32);
  const velocity=previous && Math.sign(speed)===Math.sign(previous.velocity) ?
    previous.velocity*.35+speed*.65 : speed;
  pinchZoom={point,time,velocity};
}

function smoothMobileZoom(point, ratio, decay) {
  if(!view.scale || ratio===1) return;
  pinchZoom=null;
  if(reducedMotion.matches){cameraMotion=null;transformAt(point,ratio);return;}
  const active=cameraMotion?.kind==="zoom" ? cameraMotion : null;
  const target=boundedScale((active?.target ?? view.scale)*ratio);
  cameraMotion={kind:"zoom",point,target,decay,last:active?.last ?? null};
  invalidate(true);
}

function smoothMobilePan(dx,dy) {
  if(!view.scale || (!dx && !dy)) return;
  if(reducedMotion.matches){pan(dx,dy);return;}
  if(cameraMotion?.kind!=="pan"){
    pinchZoom=null;
    cameraMotion={kind:"pan",dx:0,dy:0,decay:23,last:null};
  }
  cameraMotion.dx+=dx;
  cameraMotion.dy+=dy;
  invalidate(true);
}

function advanceCameraMotion(time) {
  const motion=cameraMotion;
  if(motion.kind==="inertia"){
    const elapsed=Math.min(zoomInertiaDuration,Math.max(motion.elapsed,time-motion.start));
    const distance=motion.velocity*zoomInertiaDecay*(Math.exp(-motion.elapsed/zoomInertiaDecay)-
      Math.exp(-elapsed/zoomInertiaDecay));
    const scale=boundedScale(view.scale*Math.exp(distance));
    anchorTransform(motion.point,scale);
    motion.elapsed=elapsed;
    if(elapsed>=zoomInertiaDuration || scale===.008 || scale===1.1) cameraMotion=null;
    return;
  }
  const elapsed=motion.last===null ? 16 : Math.min(48,Math.max(0,time-motion.last));
  motion.last=time;
  const fraction=1-Math.exp(-elapsed/motion.decay);
  if(motion.kind==="zoom"){
    const distance=Math.log(motion.target/view.scale);
    const done=Math.abs(distance*(1-fraction))<.0015;
    anchorTransform(motion.point,done ? motion.target : view.scale*Math.exp(distance*fraction));
    if(done) cameraMotion=null;
  }else{
    const done=Math.hypot(motion.dx,motion.dy)*(1-fraction)<.15;
    const dx=motion.dx*(done ? 1 : fraction), dy=motion.dy*(done ? 1 : fraction);
    translateView(dx,dy);
    motion.dx-=dx;
    motion.dy-=dy;
    if(done) cameraMotion=null;
  }
}

function touchPoint(event) {
  const rect=canvas.getBoundingClientRect();
  return {x:event.clientX-rect.left,y:event.clientY-rect.top};
}

function touchPair() {
  const [first,second]=touchContacts.values();
  const dx=second.x-first.x,dy=second.y-first.y;
  return {x:(first.x+second.x)/2,y:(first.y+second.y)/2,span:Math.hypot(dx,dy),angle:Math.atan2(dy,dx),
    firstY:first.y,secondY:second.y};
}

function angleDelta(a,b) { return Math.atan2(Math.sin(a-b),Math.cos(a-b)); }

function touchPairIntent(initial, current) {
  const radial=Math.abs(current.span-initial.span);
  const turn=Math.abs(angleDelta(current.angle,initial.angle));
  const tangential=Math.min(initial.span,current.span)*turn;
  const firstRise=current.firstY-initial.firstY, secondRise=current.secondY-initial.secondY;
  const parallel=firstRise*secondRise>0 && Math.abs(current.y-initial.y)>1.25*Math.abs(current.x-initial.x) ?
    2*Math.min(Math.abs(firstRise),Math.abs(secondRise)) : 0;
  return {tilt:parallel>=16 && parallel>1.25*Math.max(radial,tangential),
    zoom:radial>=Math.max(9,initial.span*.06),rotate:turn>=.16 && tangential>=9};
}

function moveTouchPair() {
  touchFrame=null;
  if(!touchGesture || touchContacts.size!==2) return;
  const current=touchPair();
  const initial=touchGesture.initial;
  if(current.span<12) return;
  if(initial.span<12){touchGesture.initial=touchGesture.previous=current;return;}
  const intent=touchPairIntent(initial,current);
  // Tilt moves independently. Zoom and rotation each cross their own movement threshold.
  touchGesture.mode ||= intent.tilt ? "tilt" : (intent.zoom || intent.rotate) ? "transform" : null;
  if(!touchGesture.mode) return;
  const previous=touchGesture.previous;
  if(touchGesture.mode==="tilt"){
    setCamera(view.a,view.pitch-(current.y-previous.y)*.008);
  }else{
    const ratio=touchGesture.zooming ? current.span/previous.span : intent.zoom ? current.span/initial.span : 1;
    const reference=touchGesture.rotating ? previous : initial;
    const turn=(touchGesture.rotating || intent.rotate) ? angleDelta(reference.angle,current.angle) : 0;
    touchGesture.zooming ||= intent.zoom;
    touchGesture.rotating ||= intent.rotate;
    if(ratio!==1) applyPinchZoom(initial,ratio,turn);
    else if(turn) transformAt(initial,1,turn);
  }
  touchGesture.previous=current;
}

function startCanvasTouch(event) {
  if(touchContacts.size===2) return;
  cancelCameraMotion();
  lastCanvasTouch=performance.now();
  canvas.setPointerCapture(event.pointerId);
  if(rotationAnchor) setPointerRotation(null);
  byId("tip").hidden=true;
  const point=touchPoint(event);
  touchContacts.set(event.pointerId,point);
  if(touchContacts.size===1){touchTap=point;return;}
  touchTap=null;
  const pair=touchPair();
  touchGesture={initial:pair,previous:pair,mode:null,zooming:false,rotating:false};
}

function moveCanvasTouch(event) {
  const before=touchContacts.get(event.pointerId);
  if(!before) return;
  const after=touchPoint(event);
  touchContacts.set(event.pointerId,after);
  if(touchContacts.size===2){
    if(touchFrame===null) touchFrame=requestAnimationFrame(moveTouchPair);
    return;
  }
  const anchor=touchTap || before;
  const dx=after.x-anchor.x,dy=after.y-anchor.y;
  if(touchTap && Math.hypot(dx,dy)<6) return;
  touchTap=null;
  smoothMobilePan(dx,dy);
}

function finishCanvasTouch(event, allowTap=false) {
  if(!touchContacts.has(event.pointerId)) return;
  lastCanvasTouch=performance.now();
  if(touchFrame!==null){cancelAnimationFrame(touchFrame);moveTouchPair();}
  if(touchContacts.size===2){
    if(allowTap) finishPinchZoom();
    else pinchZoom=null;
  }
  if(allowTap && touchTap && touchContacts.size===1){
    const point=touchPoint(event);
    if(Math.hypot(point.x-touchTap.x,point.y-touchTap.y)<6) selectMapHit(find(point.x,point.y,touchLineRadius));
  }
  touchContacts.delete(event.pointerId);
  if(!allowTap && !touchContacts.size) cancelCameraMotion();
  touchTap=touchGesture=null;
}

function setPointerRotation(anchor) {
  rotationAnchor=anchor;
  canvas.classList.toggle("rotating",Boolean(anchor));
  byId("camera-status").hidden=!anchor;
  byId("view-name").hidden=Boolean(anchor);
  if(anchor) byId("tip").hidden=true;
}

canvas.addEventListener("pointerdown",e=>{
  if(e.pointerType==="touch"){startCanvasTouch(e);return;}
  if(drag || e.button>2) return;
  cancelCameraMotion();
  const wasRotating=Boolean(rotationAnchor);
  if(wasRotating) setPointerRotation(null);
  if(wasRotating && e.button===0 && !e.shiftKey){e.preventDefault();return;}
  const rotate=e.shiftKey || e.button===1 || e.button===2;
  if(rotate) e.preventDefault();
  canvas.focus({preventScroll:true});
  drag={x:e.clientX,y:e.clientY,distance:0,rotate,button:e.button,wasRotating};
  canvas.setPointerCapture(e.pointerId);byId("tip").hidden=true;
});
canvas.addEventListener("pointermove",e=>{
  if(e.pointerType==="touch"){moveCanvasTouch(e);return;}
  if(drag){
    const dx=e.clientX-drag.x,dy=e.clientY-drag.y;
    drag.distance+=Math.hypot(dx,dy);drag.x=e.clientX;drag.y=e.clientY;
    if(drag.rotate){setCamera(view.a+dx*.006,view.pitch-dy*.006);}else pan(dx,dy);
    return;
  }
  if(rotationAnchor && !e.buttons){
    const [x,y]=rotationAnchor;
    rotationAnchor=[e.clientX,e.clientY];
    setCamera(view.a+(e.clientX-x)*.006,view.pitch-(e.clientY-y)*.006);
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
canvas.addEventListener("pointerup",e=>{
  if(e.pointerType==="touch"){finishCanvasTouch(e,true);return;}
  const ended=drag;
  drag=null;
  if(!ended) return;
  if(ended.button===2){
    secondaryReleaseTime=e.timeStamp;
    if(ended.distance<5 && !ended.wasRotating) setPointerRotation([e.clientX,e.clientY]);
  }else if(!ended.rotate && ended.distance<5) selectMapHit(find(e.offsetX,e.offsetY));
});
for(const type of ["pointercancel","lostpointercapture"]){
  canvas.addEventListener(type,event=>{
    if(event.pointerType==="touch") finishCanvasTouch(event);
    else drag=null;
  });
}
canvas.addEventListener("pointerenter",e=>{
  if(rotationAnchor) rotationAnchor=[e.clientX,e.clientY];
});
canvas.addEventListener("pointerleave",()=>{byId("tip").hidden=true;});
canvas.addEventListener("blur",()=>{
  if(rotationAnchor) setPointerRotation(null);
});
canvas.addEventListener("contextmenu",e=>{
  e.preventDefault();
  // Some touchpads report only a context menu. A normal secondary click may
  // fire the same event before or after pointerup, so handle that click once.
  if(e.pointerType==="touch" || touchContacts.size || performance.now()-lastCanvasTouch<350 ||
    drag || e.timeStamp-secondaryReleaseTime<350) return;
  canvas.focus({preventScroll:true});
  setPointerRotation(rotationAnchor ? null : [e.clientX,e.clientY]);
});
canvas.addEventListener("auxclick",e=>{if(e.button===1)e.preventDefault();});
canvas.addEventListener("wheel",e=>{
  e.preventDefault();
  if(!e.deltaY) return;
  cancelCameraMotion();
  const point={x:e.offsetX,y:e.offsetY};
  const unit=e.deltaMode===1 ? 16 : e.deltaMode===2 ? view.h : 1;
  transformAt(point,Math.exp(-e.deltaY*unit*.001));
},{passive:false});
canvas.addEventListener("keydown",e=>{
  if(e.key==="Escape" && rotationAnchor){e.preventDefault();setPointerRotation(null);return;}
  const deltas={ArrowLeft:[32,0],ArrowRight:[-32,0],ArrowUp:[0,32],ArrowDown:[0,-32]};
  if(deltas[e.key]){e.preventDefault();pan(...deltas[e.key]);}
  if(e.key==="+"||e.key==="-"||e.key==="="){cancelCameraMotion();view.scale=boundedScale(view.scale*(e.key==="-"?.8:1.25));invalidate(true);}
});
function enableWheelSelection(control, wheelValues) {
  const threshold=40;
  let accumulated=0, previousWheel=0;
  control.addEventListener("wheel",e=>{
    if(e.ctrlKey || !e.deltaY || control.options.length<2) return;
    e.preventDefault();
    const now=performance.now();
    const step=Math.sign(e.deltaY);
    if(now-previousWheel>180 || Math.sign(accumulated)!==step) accumulated=0;
    previousWheel=now;
    accumulated+=e.deltaMode===0 ? e.deltaY : step*threshold;
    if(Math.abs(accumulated)<threshold) return;
    accumulated=0;
    const values=wheelValues || [...control.options].slice(1).map(item=>item.value);
    const index=values.indexOf(control.value);
    const next=values[index<0 ? 0 : Math.max(0,Math.min(values.length-1,index+step))];
    if(next && next!==control.value){
      control.value=next;
      control.dispatchEvent(new Event("change",{bubbles:true}));
    }
  },{passive:false});
}

const monthSelect=byId("month");
const quickPeriod=byId("quick-period");
monthSelect.title="滾輪只切換單月，從年度首次滾動會跳到 2023 年 11 月。";
monthSelect.addEventListener("change",()=>resetData(true,true));
quickPeriod.addEventListener("change",()=>{
  monthSelect.value=quickPeriod.value;
  monthSelect.dispatchEvent(new Event("change",{bubbles:true}));
});
enableWheelSelection(monthSelect,months);
const mobileMonthSlider=byId("mobile-month-slider");
mobileMonthSlider.max=Math.max(0,months.length-1);
mobileMonthSlider.disabled=months.length===0;
function syncMobileMonth(period) {
  mobileMonthSlider.value=period.start;
  mobileMonthSlider.setAttribute("aria-valuetext",period.year ? `${period.year} 年度，拖曳可切換單月` :
    period.first.replace("-"," 年 ")+" 月");
  byId("mobile-month-label").textContent=period.year ? `${period.year} 年度` : period.first.replace("-","/");
}
function selectMobileMonth() {
  const month=months[Number(mobileMonthSlider.value)];
  if(!month || month===monthSelect.value) return;
  monthSelect.value=month;
  monthSelect.dispatchEvent(new Event("change",{bubbles:true}));
}
mobileMonthSlider.addEventListener("input",selectMobileMonth);
mobileMonthSlider.addEventListener("click",selectMobileMonth);
const routeSelect=byId("route");
routeSelect.title="停在這裡滾動可切換路線。若要查看全部路線，請點開清單選擇。";
routeSelect.addEventListener("change",()=>resetData(false));
enableWheelSelection(routeSelect);
byId("route-stop-pattern").addEventListener("change",renderRouteStopList);
byId("route-stop-list").addEventListener("click",e=>{
  const station=routeStopPoints.get(e.target.closest("button")?.dataset.stopId);
  if(!station) return;
  cancelCameraMotion();
  [view.x,view.y]=station.p;
  view.scale=Math.max(view.scale,.15);
  byId("view-name").textContent="沿途站牌｜"+station.name;
  select(station);
  invalidate(true);
});
byId("board-only-list").addEventListener("click",event=>{
  const group=boardOnlyGroups.get(event.target.closest("button")?.dataset.boardStation);
  const focus=boardingSelection(group);
  if(!focus) return;
  select(focus);
  fitPoints([...group.ids].map(id=>data.nodes[id]),"上車站｜"+group.name);
  if(compactMap.matches) setMobilePanel(false);
  canvas.focus({preventScroll:true});
});
function clearSelection() {
  for(const id of ["route","stop","destination"]) byId(id).value="";
  monthSelect.value=defaultYear.year;
  byId("station-search").value="";
  select(null);
  resetData(true,true);
}
for(const id of ["clear-selection","mobile-clear-selection"]) byId(id).addEventListener("click",clearSelection);
byId("min-flow").addEventListener("input",updateFlowThreshold);
const flowSlider=byId("min-flow"), flowButton=byId("flow-value"), flowInput=byId("flow-input");
function nextFlowPreset(current) {
  return flowPresets.find(value=>value>current) ?? flowPresets[0];
}
byId("mobile-flow-toggle").addEventListener("click",()=>{
  finishFlowEdit(false);
  flowSlider.value=nextFlowPreset(Number(flowSlider.value));
  updateFlowThreshold();
});
byId("lower-flow").addEventListener("click",()=>{
  flowSlider.value=byId("route").value ? 1 : edges.at(-1).n;
  updateFlowThreshold();
  flowSlider.focus();
});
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
byId("station-search").addEventListener("input",()=>{
  for(const field of Object.keys(stationFields)) renderStationOptions(field);
});
for(const field of Object.keys(stationFields)){
  byId(field).addEventListener("change",e=>{
    const group=stationGroups[field].get(e.target.value);
    byId(field==="stop"?"destination":"stop").value="";
    if(group){
      cancelCameraMotion();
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
let rememberedTilt=.62;
function resetTopView() {
  if(view.pitch>=.1) rememberedTilt=view.pitch;
  setCamera(0,0);
}
byId("top-view").addEventListener("click",resetTopView);
byId("mobile-top-view").addEventListener("click",resetTopView);
byId("tilted-view").addEventListener("click",()=>setCamera(view.a,rememberedTilt));
byId("mobile-tilt").addEventListener("click",()=>{
  if(view.pitch>.01){
    if(view.pitch>=.1) rememberedTilt=view.pitch;
    setCamera(view.a,0);
  }else setCamera(view.a,rememberedTilt);
});
for(const [id,ratio] of [["mobile-zoom-in",1.25],["mobile-zoom-out",.8]]){
  byId(id).addEventListener("click",()=>{
    const center={x:view.w*.5,y:view.h*.53};
    smoothMobileZoom(center,ratio,58);
  });
}
byId("north").addEventListener("click",()=>setCamera(0,view.pitch));
for(const id of ["heatmap-open","mobile-heatmap-open"]){
  byId(id).addEventListener("click",()=>{
    renderHeatmap();
    byId("heatmap").showModal();
  });
}
byId("labels").addEventListener("change",()=>invalidate());
const panelToggle=byId("mobile-panel-toggle");
const frame=map.parentElement;
let sheetPress=null, skipSheetClick=false;
function syncCompactControls() {
  const combined=region===1;
  frame.dataset.region=combined ? "combined" : regionHashes[region].slice(1);
  const compassPlace=combined && compactMap.matches ? byId("mobile-compass") : map.querySelector(".hud");
  if(byId("north").parentElement!==compassPlace) compassPlace.append(byId("north"));
  const period=periods.get(monthSelect.value) || defaultYear;
  quickPeriod.value=monthSelect.value;
  byId("quick-period-label").textContent=(period.year ? `${period.year} 年度` : period.first.replace("-","/"))+" ▾";
  const hasSelection=Boolean(selected || trackedLink);
  byId("mobile-clear-selection").hidden=combined && !hasSelection;
  const filters=["route","stop","destination"].filter(id=>byId(id).value).length;
  const directSelection=selected?.boardingOnly || selected?.routeStopId || selected?.id || selected?.heatPair;
  const count=filters+Number(Boolean(directSelection && !byId("stop").value && !byId("destination").value));
  const open=panelToggle.getAttribute("aria-expanded")==="true";
  byId("mobile-panel-action").textContent=open ? "收合篩選" :
    combined ? count ? `篩選中 (${count})` : "篩選條件" : "展開篩選";
}
function setMobilePanel(open) {
  frame.classList.toggle("panel-open",open);
  panelToggle.setAttribute("aria-expanded",open);
  syncCompactControls();
}
compactMap.addEventListener("change",syncCompactControls);
panelToggle.addEventListener("click",event=>{
  if(event.detail && skipSheetClick){skipSheetClick=false;return;}
  setMobilePanel(panelToggle.getAttribute("aria-expanded")!=="true");
});
panelToggle.addEventListener("pointerdown",event=>{
  skipSheetClick=false;
  if(event.pointerType!=="touch") return;
  sheetPress={x:event.clientX,y:event.clientY,id:event.pointerId};
  panelToggle.setPointerCapture(event.pointerId);
});
panelToggle.addEventListener("pointerup",event=>{
  if(sheetPress?.id!==event.pointerId) return;
  const rx=event.clientX-sheetPress.x,ry=event.clientY-sheetPress.y;
  sheetPress=null;
  if(Math.abs(ry)<28 || Math.abs(ry)<Math.abs(rx)) return;
  skipSheetClick=true;
  setMobilePanel(ry<0);
});
panelToggle.addEventListener("pointercancel",()=>{sheetPress=null;});
byId("panel-content").addEventListener("keydown",event=>{
  if(event.key!=="Escape" || !panelToggle.offsetWidth || event.defaultPrevented) return;
  setMobilePanel(false);
  panelToggle.focus();
});
for(const button of byId("region-labels").children)
  button.addEventListener("click",()=>setRegion(Number(button.dataset.region),true));
const railDirectionButtons=byId("rail-directions").children;
function refreshDirectionButtons() {
  byId("rail-directions").hidden=region===1;
  if(region===1) return;
  for(const button of railDirectionButtons){
    button.setAttribute("aria-pressed",button.dataset.direction===directionsByRegion[region]);
    button.title=tripScope(button.dataset.direction);
  }
}
for(const button of railDirectionButtons){
  button.addEventListener("click",()=>{
    const direction=button.dataset.direction;
    if(region===1 || direction===directionsByRegion[region]) return;
    directionsByRegion[region]=direction;
    refreshDirectionButtons();
    resetData(true,true);
  });
}
const regionFromUrl=()=>Math.max(0,regionHashes.indexOf(location.hash));
window.addEventListener("hashchange",()=>setRegion(regionFromUrl()));
referencePoints=[...new Set(baseLinks.flatMap(e=>[e.a,e.b]))].map(id=>data.nodes[id]);
const yearOptions=document.createElement("optgroup");
yearOptions.label="年度";
yearOptions.append(...years.map(period=>option(period.year,
  `${period.year} 年度（${period.first.replace("-","/")}–${period.last.replace("-","/")}）`)));
const monthOptions=document.createElement("optgroup");
monthOptions.label="單月";
monthOptions.append(...months.map(month=>option(month,month.replace("-"," 年 ")+" 月")));
monthSelect.replaceChildren(yearOptions,monthOptions);
quickPeriod.replaceChildren(yearOptions.cloneNode(true),monthOptions.cloneNode(true));
monthSelect.value=defaultYear.year;
byId("osm-credit").hidden=!data.osm;
resetData(true);
setRegion(regionFromUrl());
new ResizeObserver(resize).observe(map);
