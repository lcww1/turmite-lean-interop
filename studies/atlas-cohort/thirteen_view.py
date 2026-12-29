"""Generate an offline, interactive companion to THIRTEEN.md."""
import argparse
import json
from pathlib import Path

from verify_thirteen import Walk, reconstruct


def inputs():
    # Reconstruct from blank, checking the pinned one-period Atlas digest.
    states = reconstruct(Walk)
    rows = []
    for t in range(652):
        x,y,h,tape = states[t]
        rows.append([x,y,h,tape.get((x,y),0)])

    def frame(t):
        xs,ys = zip(*(r[:2] for r in rows[t:t+180]))
        return [min(xs),max(xs),min(ys),max(ys)]

    def accepts(t,box):
        # Test the four conditions directly on the two finite-support tapes.
        x,y,h,start = states[t]
        a,b,k,finish = states[t+180]
        if (a,b,k) != (x+2,y+2,h):
            return False
        l,r,s,n = box
        for i in range(l,r+1):
            for j in range(s,n+1):
                c = start.get((i,j),0)
                if i+2<=r and j+2<=n:
                    if c != finish.get((i+2,j+2),0):
                        return False
                else:
                    if c:
                        return False
                    # All subsequent forward translates lie outside the box.
                    for p,q in start:
                        if p>i and p-i==q-j and (p-i)%2==0:
                            return False
        return True

    boxes = []
    for t in range(472):
        box = frame(t)
        if accepts(t,box) != (t>=291):
            raise ValueError('Unexpected rectangle result at '+str(t))
        if t>=291 and (not boxes or box!=boxes[-1][1:]):
            boxes.append([t,*box])
    if [b[0] for b in boxes]!=[291,320,346,351,373,414,440,445,471]:
        raise ValueError('Unexpected changes in the departure box')
    return dict(rows=rows,boxes=boxes,word=Walk.word)


PAGE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
<title>Four onsets · LLLLLLRRRRLRL</title>
<style>
:root{--paper:#f6f5ee;--ink:#1a302f;--grey:#526563;--line:#d8dfd7;--teal:#076d60;--sea:#d1ebe2;--brick:#a53e22;--peach:#ffdfcc;--mono:ui-monospace,'SFMono-Regular',Consolas,monospace}
*{box-sizing:border-box}
body{margin:0;color:var(--ink);background:var(--paper);font:15px/1.5 -apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif}
main{max-width:1080px;margin:auto;padding:25px 32px 36px}
button,input{font:inherit;color:inherit;cursor:pointer;touch-action:manipulation}
button{background:transparent;border:1px solid var(--line);border-radius:8px;min-height:40px;line-height:1.2;transition:background .1s}
button:hover{border-color:var(--teal);background:#eff8f3}
button[aria-pressed=true]{background:var(--ink);color:white;border-color:var(--ink)}
button:disabled{opacity:.37;cursor:default}
:focus-visible{outline:3px solid #cc6a15;outline-offset:2px}
h1,h2,h3,p,figure{margin:0}
h1,h2,h3{font-family:Georgia,serif;font-weight:400;line-height:1.08;letter-spacing:-.033em}
h1{font-size:clamp(32px,4.4vw,49px)}
h2{font-size:clamp(26px,3.2vw,34px)}
code,.mono,output{font:500 14px/1.45 var(--mono);letter-spacing:-.02em}
header,.row,.mode,.legend,.links,.controls,.range,.mast{display:flex;align-items:center}
header,.row,.mast{justify-content:space-between;gap:12px}
header{margin:7px 0 19px}
.mast,.label{font:650 11px/1.45 var(--mono);letter-spacing:.105em;text-transform:uppercase;color:var(--teal)}
.mast span{display:flex;align-items:center;gap:8px}
.mast code{font-weight:650;letter-spacing:.08em;color:var(--ink)}
.dek{max-width:250px;font-size:14px;color:var(--grey)}
#milestones{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-bottom:13px}
#milestones button{text-align:left;padding:12px 15px;display:flex;align-items:center;gap:12px;font-weight:550;background-color:#fdfef9}
#milestones button[aria-pressed=true]{background:var(--teal);border-color:var(--teal)}
#milestones b{font:500 23px/1 var(--mono);letter-spacing:-.055em}
.sheet{border:1px solid var(--line);background:#fff;border-radius:16px;box-shadow:0 3px 12px #20333106}
.controls{gap:8px;padding:14px 20px;border-bottom:1px solid var(--line)}
.controls button{width:40px;padding:0;display:grid;place-items:center;font-size:21px}
#play{background:var(--teal);color:white;border-color:var(--teal)}
#play svg{width:18px}
#now{font-size:17px;font-weight:650;min-width:85px;text-align:center}
.range{flex:1;gap:10px;margin-left:12px;font:12px var(--mono);color:var(--grey)}
input[type=range]{accent-color:var(--teal);min-width:0;width:100%;margin:0;height:35px}
#lag{display:flex;gap:4px;margin-left:12px}#lag button{width:auto}
.mode button,#lag button{font-size:13px;font-weight:550;padding:6px 12px}
.content{display:grid;grid-template-columns:1.12fr 1fr}
figure{min-width:0;padding:17px 21px 14px;border-right:1px solid var(--line)}
#boxText{font-size:13px;font-weight:600}
.mode{gap:4px}
.mode button{min-height:35px}
#board{display:block;width:100%;max-width:450px;margin:3px auto;overflow:visible;user-select:none}
#board text,#curve text{font-family:var(--mono);pointer-events:none}
#board .hit{cursor:crosshair;fill:transparent;stroke:transparent;stroke-width:2.5}
#board .hit:hover{stroke:#143630}
#board .hit.selected{stroke:#143630;stroke-width:2.5}
.legend{font-size:12px;gap:13px;flex-wrap:wrap;justify-content:center;color:var(--grey)}
.legend span{display:flex;align-items:center;gap:5px}
.key{display:inline-block;width:13px;height:13px;border-radius:3px;border:1px solid var(--line)}
#probe{display:block;text-align:center;margin:10px -3px 0;min-height:21px;font:13px/1.5 var(--mono);color:var(--ink)}
aside{padding:24px 26px 22px;min-width:0}
#story{margin-top:8px}
#why{font-size:15px;color:var(--grey);margin-top:10px}
#why b{color:var(--ink);font-weight:600}
table{border-collapse:collapse;width:100%;margin:16px 0 14px;font:14px/1.2 var(--mono)}
th,td{text-align:left;padding:8px 4px;border-bottom:1px solid #e3e8e3;font-weight:500}
th:first-child{padding-left:0;font:13px/1.25 -apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;color:var(--grey)}
td{font-size:14px}
thead th{color:var(--teal);font-weight:600}
#test{padding:12px 14px;background:#eff6f2;border-radius:8px;font-size:14px;color:#285949}
#test.bad{background:#fff1e7;color:#7d361d}
#test b{display:block}
.links{gap:6px;flex-wrap:wrap;margin-top:14px}
.links button{padding:6px 10px;font-size:13px;min-height:37px}
section{margin-top:19px;padding:23px 25px}
section p{margin-top:6px;color:var(--grey);max-width:80ch}
#sizes{display:grid;grid-template-columns:repeat(9,1fr);gap:5px;margin-top:12px}
#sizes button{font:13px/1.45 var(--mono);min-height:64px;padding:5px}
#sizes small{display:block;opacity:.88;font:11px/1.5 var(--mono)}
#sizes b{font-size:16px}
#curve{display:block;width:100%;max-height:138px;margin-top:11px}
#summary{font-size:14px;font-family:var(--mono);margin-top:12px;color:var(--teal)}
footer{padding-top:17px;font-size:13px;color:var(--grey)}
@media(max-width:930px){
main{padding:20px 18px}#milestones button{gap:8px;padding:12px}
aside{padding:18px}figure{padding:14px}#lag{margin-left:1px}.legend{gap:8px}
#sizes{grid-template-columns:repeat(3,1fr)}#sizes button{min-height:52px}#sizes small{font-size:12px}
}
@media(max-width:760px){
main{padding:16px 12px}header{display:block;margin-bottom:13px}.dek{max-width:none;margin-top:5px}
#milestones button{display:block;text-align:center;font-size:12px;padding:9px 1px}
#milestones b{display:block;margin-bottom:4px;font-size:19px}
#milestones{gap:4px;margin-bottom:9px}.mast,.label{font-size:10px}.mast code{font-size:12px}
.content{grid-template-columns:1fr}figure{border-right:0;border-bottom:1px solid var(--line);padding:12px}
.controls{flex-wrap:wrap;padding:9px 12px 0;gap:6px}
.controls button{width:35px;min-height:37px}#now{min-width:72px;font-size:15px}
#lag{margin-left:auto}#lag button{width:auto;padding:6px 9px;font-size:12px}
.range{order:9;flex:1 0 100%;margin:0}#board{max-width:395px}
#probe{font-size:12px;margin-top:8px}.legend{font-size:11px;gap:9px}
aside,section{padding:17px}.mode button{padding:6px 10px}#boxText{font-size:12px}
#curve{max-height:110px}#summary{font-size:13px}
}
@media(max-width:385px){
main{padding:10px 7px}.mast{font-size:9px}.mast code{font-size:10px}
#lag button{padding:4px 7px}.controls{padding:8px 8px 0;gap:4px}#now{min-width:65px;font-size:14px}
.controls button{width:31px}.legend{gap:6px}.key{width:10px;height:10px}
#probe{font-size:11px}#sizes small{font-size:10px}#sizes b{font-size:14px}
}
@media(prefers-reduced-motion:reduce){button{transition:none}}
</style>
</head>
<body>
<main>
<div class="mast">
<span><svg width="24" height="21" viewBox="0 0 24 21" aria-hidden="true"><path fill="#8ec9b6" d="M1 12h8v8H1z"/><path fill="#247f6f" d="M8 6h8v8H8z"/><path fill="#143c36" d="M15 0h8v8h-8z"/></svg>TurmiteLean · Atlas</span>
<code>LLLLLLRRRRLRL</code>
</div>
<header>
<h1>One highway, four onsets</h1>
<p class="dek">The ant moves two cells east and two north every 180 steps. When does the pattern start?</p>
</header>
<nav id="milestones" aria-label="Jump to an onset">
<button data-t="210"><b>210</b> Position</button>
<button data-t="211"><b>211</b> Heading</button>
<button data-t="233"><b>233</b> Observation</button>
<button data-t="291"><b>291</b> Rectangle</button>
</nav>
<div class="sheet">
<div class="controls">
<button id="play" aria-label="Play" title="Play or pause"></button>
<button id="prev" aria-label="Previous move" title="Previous move">‹</button>
<output id="now" for="time">Move 233</output>
<button id="next" aria-label="Next move" title="Next move">›</button>
<label class="range">0<input type="range" id="time" min="0" max="471" value="233" aria-label="Moves completed">471</label>
<div id="lag" role="group" aria-label="Comparison lag">
<button data-q="180">+180</button><button data-q="90">+90</button>
</div>
</div>
<div class="content">
<figure>
<div class="row">
<div class="mode" role="group" aria-label="Board view">
<button id="phases">Phases</button><button id="path">Path</button>
</div><strong id="boxText" class="mono"></strong>
</div>
<svg id="board" viewBox="0 0 446 436" role="img" tabindex="0" aria-describedby="probe" aria-label="Phase comparison"></svg>
<div class="legend" id="legend"></div>
<figcaption id="probe" aria-live="polite"></figcaption>
</figure>
<aside>
<p class="label" id="kicker"></p>
<h2 id="story"></h2>
<p id="why"></p>
<table aria-label="Head positions, headings and phases">
<thead><tr><th>After</th><th id="first"></th><th id="last"></th></tr></thead>
<tbody id="values"></tbody>
</table>
<div id="test"></div>
<div class="links" id="links" aria-label="Related moves"></div>
</aside>
</div>
</div>
<section class="sheet">
<h2>How small can the rectangle be?</h2>
<p>Each box encloses the 180 departure cells, counting repetitions. From 291 on, the smallest enclosing box also passes the full test. The chart shows area in cells by start time. Choose a range to inspect its first box.</p>
<svg id="curve" role="img" aria-label="Area of the tight box, from 35 to 48 cells" viewBox="0 0 900 132"></svg>
<div id="sizes"></div>
<p id="summary"></p>
</section>
<footer>
<p>Blank start at (0, 0), facing north. A move reads the phase, turns, advances the phase modulo 13 and steps forward. Times count completed moves. East is right and north is up. Focus the phase grid and use the arrow keys to inspect cells.</p>
<p>Independent replay of the Atlas trace. The Lean proofs in <code>Thirteen</code> establish the infinite statements. This diagram displays finite comparisons.</p>
</footer>
<noscript>Open the file in a browser with JavaScript enabled to explore the walk.</noscript>
</main>
<script>
'use strict';
const {rows,boxes,word}=@@DATA@@;
const get=id=>document.getElementById(id), every=sel=>Array.from(document.querySelectorAll(sel));
const set=(id,str)=>get(id).textContent=str;
const press=(button,f)=>button.setAttribute('aria-pressed',String(f));
const n=v=>String(v).replace('-','−'), coord=(x,y)=>'('+n(x)+', '+n(y)+')';
const teal='#076d60',ink='#173b36',red='#9e381a',gray='#536865';
const fmtBox=(l,r,s,u)=>'['+n(l)+', '+r+'] × ['+n(s)+', '+u+']';
const cardinal=['↑ N','→ E','↓ S','← W'];
const tapes=[], tape=new Map();
const key=(x,y)=>x+','+y;
rows.forEach(([x,y,h,c])=>{
  if((tape.get(key(x,y))||0)!==c)throw Error('Corrupt phase data');
  tapes.push(new Map(tape));
  tape.set(key(x,y),(c+1)%13);
});
const read=(i,x,y)=>tapes[i].get(key(x,y))||0;
const label=(x,y,str,size=14,color=ink,weight=500,extra='')=>
  `<text x="${x}" y="${y}" text-anchor="middle" dominant-baseline="central" font-size="${size}" fill="${color}" font-weight="${weight}" ${extra}>${str}</text>`;
const rect=(x,y,w,h,fill,opt='')=>
  `<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${fill}" ${opt}/>`;
let t=233,q=180,path=false,selected=null,timer=null;
function snapshot(){
  const points=rows.slice(t,t+q), d=q/90;
  const places=new Set(points.map(([x,y])=>key(x,y)));
  const xs=points.map(r=>r[0]),ys=points.map(r=>r[1]);
  const l=Math.min(...xs),r=Math.max(...xs),s=Math.min(...ys),u=Math.max(...ys);
  const first=rows[t],last=rows[t+q],expected=[first[0]+d,first[1]+d];
  const conflicts=[];
  for(let y=s;y<=u;y++)for(let x=l;x<=r;x++)
    if(read(t,x,y)!==read(t+q,x+d,y+d))conflicts.push([x,y]);
  const pos=expected[0]===last[0]&&expected[1]===last[1];
  return {l,r,s,u,d,places,first,last,expected,conflicts,pos,pass:q===180&&t>=291};
}
function inspect(z,x,y){
  const a=read(t,x,y),b=read(t+q,x+z.d,y+z.d);
  set('probe',coord(x,y)+' → '+coord(x+z.d,y+z.d)+'  ·  phase '+a+(a===b?' = ':' ≠ ')+b);
}
function board(z){
  const {l,r,s,u,d,places,first,last,expected,conflicts,pass}=z;
  const [x0,y0,h]=first,[x1,y1]=last,[ex,ey]=expected;
  // Keep a stable nine-by-nine viewport around this block and the landing.
  const left=Math.max(Math.max(r,x1,ex)-8,Math.min(-1,l,x1,ex));
  const bottom=Math.max(Math.max(u,y1,ey)-8,Math.min(-2,s,y1,ey));
  const X=x=>58+(x-left)*44,Y=y=>373-(y-bottom)*44;
  const inside=(x,y)=>x>=l&&x<=r&&y>=s&&y<=u;
  const forcing=q===180&&t>=233&&t<=290;
  const stroke=pass?teal:red;
  let svg='',hits='';
  if(selected&&!inside(...selected))selected=null;
  const target=selected||(forcing?[1,-1]:conflicts[0])||[x0,y0];
  for(let i=0;i<9;i++){
    svg+=label(X(left+i),414,n(left+i),14,gray)+label(17,Y(bottom+i),n(bottom+i),14,gray);
  }
  svg+=label(432,414,'x',14,gray)+label(17,414,'y',14,gray);
  for(let x=left;x<left+9;x++)for(let y=bottom;y<bottom+9;y++){
    const cx=X(x),cy=Y(y),here=inside(x,y),visited=places.has(key(x,y));
    const a=read(t,x,y),b=read(t+q,x+d,y+d),bad=here&&a!==b;
    const fill=bad&&!path?'#ffdfcc':visited?'#d1ebe2':here?'#f2f5ee':'#fff';
    svg+=rect(cx-22,cy-22,44,44,fill,'stroke="#dfe6df"');
    if(here&&!path){
      svg+=label(cx,cy,bad?a+'/'+b:a,bad?14:17,bad?red:visited?ink:gray,bad?700:500);
    }else if(!here&&a&&!path){
      svg+=label(cx,cy,a,13,'#84948e');
    }
    if(here){
      const pick=target[0]===x&&target[1]===y;
      hits+=rect(cx-20,cy-20,40,40,'transparent',
        `class="hit${pick&&!path?' selected':''}" rx="4" data-x="${x}" data-y="${y}"`);
    }
  }
  svg+=rect(X(l)-22,Y(u)-22,(r-l+1)*44,(u-s+1)*44,'none',
    `stroke="${stroke}" stroke-width="2.5" ${pass?'':'stroke-dasharray="7 4"'}`);
  if(path){
    const pts=rows.slice(t,t+q+1).map(([x,y])=>X(x)+','+Y(y)).join(' ');
    svg+=`<polyline points="${pts}" fill="none" stroke="#478779" stroke-width="4" stroke-linejoin="round"/>`;
    const pin=(x,y,text,color)=>`<circle cx="${X(x)}" cy="${Y(y)}" r="16" fill="${color}" stroke="white" stroke-width="2"/>`+
      label(X(x),Y(y),text,17,'white',700);
    if(!z.pos){
      svg+=`<circle cx="${X(ex)}" cy="${Y(ey)}" r="19" fill="#fff6e8" stroke="${red}" stroke-width="2" stroke-dasharray="4 2"/>`+
        label(X(ex),Y(ey),'?',19,red,700);
    }
    if(x0===x1&&y0===y1)svg+=pin(x0,y0,'S/F',ink);
    else svg+=pin(x0,y0,'S',ink)+pin(x1,y1,'F',teal);
    svg+=`<path d="M-6 -18L0 -25L6 -18Z" transform="translate(${X(x0)},${Y(y0)}) rotate(${h*90})" fill="${ink}"/>`;
  }else{
    if(forcing){
      const ax=X(1)-15,ay=Y(3),bx=X(3),by=Y(-1)+17;
      svg+=`<path d="M${ax} ${ay}V${by}H${bx}" stroke="${red}" fill="none" stroke-width="2" stroke-dasharray="4 3"/>`;
      for(const [x,y,letter] of [[ax,ay,'A'],[bx,by,'B']]){
        svg+=`<circle cx="${x}" cy="${y}" r="9" fill="${red}"/>`+label(x,y,letter,12,'#fff',700);
      }
    }
    svg+=`<path d="M-6 -13L0 -20L6 -13Z" transform="translate(${X(x0)},${Y(y0)}) rotate(${h*90})" fill="${ink}"/>`;
  }
  const el=get('board');
  el.innerHTML=svg+hits;
  el.setAttribute('aria-label',(path?'Path':'Phase comparison')+' from '+t+' to '+(t+q)+
    '. Box '+fmtBox(l,r,s,u)+'. '+conflicts.length+' conflicting cells.');
  set('boxText',`${r-l+1} × ${u-s+1} · ${(r-l+1)*(u-s+1)} cells`);
  const item=(color,title)=>`<span><i class="key" style="background:${color}"></i>${title}</span>`;
  get('legend').innerHTML=path?'<span>S · Start</span><span>F · Finish</span>'+
    (z.pos?'':'<span>? · Predicted finish</span>')+item('#d1ebe2','Visited'):
    item('#d1ebe2','Visited')+item('#f2f5ee','Unvisited')+
    item('#ffdfcc','Phase conflict')+'<span>▲ Heading</span>';
  if(path)set('probe','Expected '+coord(ex,ey)+' · actual '+coord(x1,y1));
  else inspect(z,...target);
  el.onkeydown=e=>{
    const v={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[e.key];
    if(!v||path)return;
    e.preventDefault();e.stopPropagation();
    const x=target[0]+v[0],y=target[1]+v[1];
    if(inside(x,y)){selected=[x,y];board(z)}
  };
  el.onclick=e=>{
    if(!e.target.dataset.x)return;
    selected=[Number(e.target.dataset.x),Number(e.target.dataset.y)];
    if(!path)board(z);
    else inspect(z,...selected);
  };
}
function explain(z){
  const {l,r,s,u,first,last,expected,conflicts,pos,pass}=z;
  const show=(heading,title,body)=>{
    set('kicker',heading);set('story',title);get('why').innerHTML=body;
  };
  let links=[];
  const jumps=(...ids)=>ids.map(i=>[i,String(i),180]);
  if(q===90){
    const expectedCell=coord(...expected),actual=coord(...last);
    show('Half-period test','Could 90 moves work?',
      'The drift would have to be (1, 1). '+
      (pos?'These two positions happen to align. Try the counterexample at 233.':
      'From '+coord(...first)+' the prediction is <b>'+expectedCell+'</b>. The ant reaches <b>'+actual+'</b>.')+
      ' The mismatch at 233 rules out this lag even on a later tail, since the 180-step drift carries it forward.');
    links=[[233,'233 + 90',90],[233,'Restore 180',180]];
  }else if(t<210){
    show('Before position agreement','The path still diverges',
      'Check the last failure at move 209. The ant is at (1, −2), so a (2, 2) shift predicts (3, 0). At 389 it reaches <b>(3, 2)</b>.');
    links=jumps(0,209,210);
  }else if(t===210){
    show('01 / Position','Opposite headings, same exit',
      'Positions now agree up to translation. The ant turns right from north at 210 and left from south at 390. Both steps go <b>east</b>.');
    links=jumps(209,210,211);
  }else if(t<233){
    show('02 / Heading','Same turns, different reads',
      'The headings and turns now agree. Four pairs of phases still differ, all giving left turns. Try each mismatch below. The last one is <b>1 versus 3</b> at 232 and 412.');
    links=jumps(222,224,230,232);
  }else if(t<291){
    show('03 / Observation',t===233?'The reads agree from here':'One corner still blocks the box',
      (t===233?'The ant visits 32 of 40 sites in this block. Three unused sites disagree with their translates. ':'The reads repeat, but one unused site still disagrees. ')+
      '<b>A</b> at 290 fixes column 1 and <b>B</b> at 302 fixes row −1. Their intersection <b>(1, −1)</b> has phase 1, against 4 at (3, 1).');
    links=[[233,'233',180],[290,'A · 290',180],[302,'B · 302',180],[291,'291',180]];
  }else{
    show('04 / Rectangle',t===291?'The corner drops out':'The whole box agrees',
      (t===291?'The move from (1, 3) to (2, 3) removes the final departure in column 1. ':t===302?
      'This is departure B at (3, −1). Departure A at 290 is now behind us. ': '')+
      'The smallest box is <b>'+fmtBox(l,r,s,u)+'</b>. Every site agrees with its translated copy. The leading edge and the forward strip pass the blankness checks.');
    links=jumps(290,291,302,320,471);
  }
  if(q===180)links.push([233,'Try 90 moves',90]);
  set('first','t = '+t);set('last','t = '+(t+q));
  const row=(field,fn)=>'<tr><th scope="row">'+field+'</th><td>'+fn(first)+'</td><td>'+fn(last)+'</td></tr>';
  get('values').innerHTML=row('Cell',r=>coord(...r))+row('Heading',r=>cardinal[r[2]])+
    row('Read → turn',r=>r[3]+' → '+word[r[3]]);
  const status=get('test');
  status.classList.toggle('bad',!pass);
  const count=conflicts.length+(conflicts.length===1?' phase conflict':' phase conflicts');
  status.innerHTML='<b>'+(pass?'Full rectangle verified':q===90?'Half-period excluded':'Full rectangle fails')+
    ' · '+count+'</b>'+(path?'The path includes the final landing. Only departures determine the box.':
    'Inside the outline, a single phase means a match. Pairs give the earlier and later phases in order. Select a cell for both coordinates.');
  const group=get('links');
  group.replaceChildren(...links.map(([t0,title,q0])=>{
    const b=document.createElement('button');
    b.textContent=title;b.dataset.jump=t0;
    b.onclick=()=>jump(t0,q0);press(b,t===t0&&q===q0);
    return b;
  }));
}
function sizes(){
  const area=([_,l,r,s,u])=>(r-l+1)*(u-s+1);
  const W=Math.max(350,Math.min(900,get('curve').clientWidth));
  get('curve').setAttribute('viewBox','0 0 '+W+' 132');
  const X=t=>42+(W-70)*(t-291)/180,Y=a=>98-6*(a-35);
  let svg='';
  for(const a of [35,40,48]){
    svg+=`<path d="M42 ${Y(a)} H${X(471)}" stroke="#dde5df"/>`+label(18,Y(a),a,15,gray);
  }
  let line='M42 '+Y(area(boxes[0]));
  boxes.slice(1).forEach(b=>line+='H'+X(b[0])+'V'+Y(area(b)));
  svg+=`<path d="${line}V104H42Z" fill="#d1ebe2" opacity=".66"/><path d="${line}" fill="none" stroke="${teal}" stroke-width="3"/>`;
  for(const i of [291,336,381,426,471])svg+=label(X(i),121,i,15,gray);
  const index=boxes.filter(b=>b[0]<=t).length-1;
  const selected=q===180&&index>=0;
  if(selected){
    const b=boxes[index],a=area(b);
    svg+=`<path d="M${X(t)} 10V104" stroke="${red}" stroke-width="2"/><circle cx="${X(t)}" cy="${Y(a)}" r="6" fill="${red}" stroke="white" stroke-width="2"/>`;
    set('summary','At '+t+' · '+fmtBox(...b.slice(1))+' · '+a+' cells');
  }else set('summary','The smallest area is 35 cells, first reached at 320.');
  get('curve').innerHTML=svg;
  every('#sizes button').forEach((b,i)=>press(b,selected&&i===index));
}
boxes.forEach(([start,l,r,s,u],i)=>{
  const b=document.createElement('button'),end=i+1<boxes.length?boxes[i+1][0]-1:start;
  b.innerHTML='<small>'+start+(end>start?'–'+end:'')+'</small><b>'+(r-l+1)+' × '+(u-s+1)+'</b>';
  b.onclick=()=>{
    jump(start,180);
    if(get('board').getBoundingClientRect().top<0)get('milestones').scrollIntoView({block:'start'});
  };
  b.title=fmtBox(l,r,s,u);
  get('sizes').appendChild(b);
});
function render(){
  const z=snapshot();
  every('#milestones button').forEach(b=>press(b,q===180&&t===Number(b.dataset.t)));
  every('#lag button').forEach(b=>press(b,q===Number(b.dataset.q)));
  press(get('phases'),!path);press(get('path'),path);
  get('prev').disabled=t===0;get('next').disabled=t===471;
  get('time').value=t;set('now','Move '+t);
  board(z);explain(z);sizes();
}
function playback(on){
  if(timer!==null)clearInterval(timer);
  timer=null;
  if(on){
    if(t===471){t=0;render()}
    timer=setInterval(()=>{t++;render();if(t===471)playback(false)},400);
  }
  get('play').setAttribute('aria-label',on?'Pause':'Play');
  get('play').innerHTML='<svg viewBox="0 0 20 20" fill="currentColor" aria-hidden="true"><path d="'+
    (on?'M4 3h4v14H4zM12 3h4v14h-4z':'M5 2L18 10L5 18Z')+'"/></svg>';
}
function jump(at,lag){
  playback(false);selected=null;
  t=at;
  if(lag){q=lag;path=lag===90}
  render();
}
get('time').oninput=e=>jump(Number(e.target.value));
get('prev').onclick=()=>jump(Math.max(0,t-1));
get('next').onclick=()=>jump(Math.min(471,t+1));
get('play').onclick=()=>playback(timer===null);
get('phases').onclick=()=>{path=false;render()};
get('path').onclick=()=>{path=true;render()};
every('#milestones button').forEach(b=>b.onclick=()=>jump(Number(b.dataset.t),180));
every('#lag button').forEach(b=>b.onclick=()=>jump(t,Number(b.dataset.q)));
document.addEventListener('keydown',e=>{
  if(e.target===get('time')||e.altKey||e.ctrlKey||e.metaKey)return;
  if(e.key==='ArrowRight')get('next').click();
  if(e.key==='ArrowLeft')get('prev').click();
});
window.addEventListener('resize',sizes);
playback(false);render();
</script>
</body>
</html>
'''


def generate():
    return PAGE.replace('@@DATA@@', json.dumps(inputs(),separators=(',',':')))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',required=True,type=Path,help='standalone HTML output file')
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(generate(),encoding='utf-8')
    print(args.output)
