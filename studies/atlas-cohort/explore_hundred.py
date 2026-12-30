"""Build a self-contained explorer from short62.html and both Lean proof exports."""
import argparse
import csv
from io import StringIO
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
NEW = HERE/'short38-verified.csv'

STYLE = """
#motion{display:block;width:100%;height:315px;margin:auto}
#facts{overflow-wrap:anywhere}#facts code{font-size:13px}
#transition{font:25px/1.2 Georgia,serif;margin-bottom:6px}
#offsets button[aria-pressed=true],#examples button[aria-pressed=true]{color:white;background:var(--teal)}
#examples{margin-top:16px}#examples button,#offsets button{padding:6px 10px}
#balance{background:#e9f4ef;color:#134b43;padding:9px 11px;border-radius:6px;font-size:14px}
#effect{margin:13px 0 6px;font-size:15px}#edges .legend .out{color:#a53d1e}
#edges .legend .in{color:#006259}#edges .legend span{white-space:nowrap}
@media(max-width:780px){#motion{height:255px}#transition{font-size:22px}#examples{gap:6px}}
"""

PANEL = """
<div class="figure" id="edges">
<div class="plot"><svg id="motion" role="img" aria-label="Sliding departure window"></svg>
<div class="legend"><span class="out">− Removed · dashed box</span>
<span class="in">+ Added · solid box</span></div></div>
<div class="side">
<div id="transition" aria-live="polite"></div><small id="where"></small>
<div class="step"><button id="back" aria-label="Previous offset">−</button>
<input type="range" aria-label="Offset from observation onset" min="0" id="offset">
<button id="forward" aria-label="Next offset">+</button></div>
<nav id="offsets" aria-label="Paired changes and wrap"></nav>
<p id="effect"></p><p id="balance"></p>
<button id="inspect">Test this start ↓</button>
</div></div>
<details class="guide"><summary>How the box count works</summary>
<p>At offset zero, start at the first repeating observation. A window contains one period of
departures. Slide by one move to remove the first departure and add the next one.
The shaded strips show exactly which cells leave or enter the tight box.</p>
<p>A run is a maximal consecutive set of identical boxes in the first period of starts.
The four edges move a total of 2(|dx| + |dy|) cells over a period. Adding one gives the general
run bound. Two edges moving together use two units for a single change. The wrap from the
last offset to the translated first box lies outside the list of starts.</p>
<p>Count one deduction per paired change and one if the box changes at the wrap.
A paired wrap would count in both categories. Here 41 wraps change, and nine paired changes
occur across eight words, all before the wrap. The 100 words have 1,666 runs against a combined bound of 1,716.
Lean proves the accounting identity. This page replays the moves to display the offsets.</p></details>
<h2 id="test">Test a rectangle</h2>
<p class="lead">The box counts above concern geometry. Test the phase field separately here,
or use “Test this start” above to compare the tapes at the selected offset.</p>
"""

GROUPS = """
const paired=r=>r.run_bound-r.box_runs-Number(!inside(r));
const groups=[['All 100',()=>true],['First 62',(_,i)=>i<62],['Next 38',(_,i)=>i>=62],
 ['First 22 of 38',(r,i)=>i>=62&&r.clock+r.period<=10000],['Last 16 of 38',(r,i)=>i>=62&&r.clock+r.period>10000],
 ['Paired changes',paired],['Changing wrap',r=>!inside(r)],['Two deductions',r=>r.run_bound-r.box_runs===2],
 ['Four distinct clocks',r=>r.clock>r.pose&&r.delay],['Immediate',r=>!r.delay],
 ['Prior cell inside',inside],['Other obstruction',r=>!inside(r)&&r.delay],['Longer than a period',r=>r.delay>r.period]]
 .map(([name,f],i)=>[i<5?name:name+' · '+rows.filter(f).length,f]);
"""

SLIDE = """
function inspectWindows(r){
 const p=r.period,points=replay(r,r.clock).path.concat(replay(r,r.clock+p).path);
 const X=new Map(),Y=new Map(),boxes=[],pairs=[];
 const outside=([x,y],[w,e,s,n])=>x<w||x>e||y<s||y>n;
 const change=(M,x,n)=>{const v=(M.get(x)||0)+n;if(v)M.set(x,v);else M.delete(x)};
 const update=([x,y],n)=>{change(X,x,n);change(Y,y,n)};
 const hull=()=>[Math.min(...X.keys()),Math.max(...X.keys()),Math.min(...Y.keys()),Math.max(...Y.keys())];
 points.slice(0,p).forEach(z=>update(z,1));boxes.push(hull());
 let runs=1,wrap=0;
 for(let i=0;i<p;i++){
   update(points[i],-1);update(points[i+p],1);
   const next=hull(),moves=next.filter((v,j)=>v!==boxes[i][j]).length;
   boxes.push(next);
   const loss=outside(points[i],next),gain=outside(points[i+p],boxes[i]);
   if(moves!==Number(loss)+Number(gain))throw Error('Unexpected edge motion at '+r.rule+' '+i);
   if(loss&&gain)pairs.push(i);
   if(i===p-1)wrap=Number(moves>0);else if(moves)runs++;
 }
 if(runs!==r.box_runs||wrap!==Number(!inside(r))||pairs.length!==paired(r)||pairs.includes(p-1))
   throw Error('Window count mismatch for '+r.rule);
 const slider=el('offset'),buttons=el('offsets');
 slider.max=p-1;buttons.replaceChildren();
 function slide(i){
   slider.value=i;el('back').disabled=i===0;el('forward').disabled=i===p-1;
   for(const btn of buttons.children)btn.setAttribute('aria-pressed',+btn.value===i);
   const a=boxes[i],b=boxes[i+1],out=points[i],added=points[i+p],seam=i===p-1;
   const names=['west','east','south','north'],diff=[];
   a.forEach((v,j)=>{if(v!==b[j])diff.push(names[j]+' edge moves from '+v+' to '+b[j])});
   const kind=diff.length===2?'Paired change':diff.length?'One edge moves':'Unchanged box';
   el('transition').textContent=kind+(seam?' · wrap':'');
   el('where').textContent='Offset '+num(i)+' → '+num(i+1)+' · start '+num(r.clock+i);
   el('effect').textContent='Remove ('+out.join(', ')+') and add ('+added.join(', ')+'). '+
    (diff.length?'The '+diff.join(' and the ')+'.':'All four bounds stay fixed.')+
    (seam?' This step reaches the translated first window.':'');
   el('balance').textContent=r.run_bound+' bound − '+pairs.length+' paired − '+wrap+' wrap = '+runs+' runs';
   const svg=el('motion'),l=Math.min(a[0],b[0]),u=Math.max(a[1],b[1]),d=Math.min(a[2],b[2]),t=Math.max(a[3],b[3]);
   svg.setAttribute('viewBox',[l-1.25,-t-1.25,u-l+2.5,t-d+2.5].join(' '));
   svg.setAttribute('aria-label',el('where').textContent+'. '+el('effect').textContent);
   const rect=([w,e,s,n],style)=>`<rect x="${w-.5}" y="${-n-.5}" width="${e-w+1}" height="${n-s+1}" ${style}/>`;
   const mark=([x,y],color,plus)=>`<g transform="translate(${x} ${-y})"><circle r=".45" fill="${color}"/>
    <path d="M-.27 0H.27 ${plus?'M0 -.27V.27':''}" stroke="#fff" stroke-width=".115"/></g>`;
   const center=[Math.max(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[2],b[2]),Math.min(a[3],b[3])];
   svg.innerHTML=rect(a,'fill="#fbc6ad"')+rect(b,'fill="#93dec8"')+rect(center,'fill="url(#tile)"')+
    '<polyline fill="none" stroke="#618b84" opacity=".68" stroke-width=".13" points="'+
    points.slice(i,i+p+1).map(([x,y])=>x+','+(-y)).join(' ')+'"/>'+
    rect(b,'fill="none" stroke="#026b5e" stroke-width=".15"')+
    rect(a,'fill="none" stroke="#a4421b" stroke-dasharray=".37 .25" stroke-width=".095"')+
    mark(out,'#a53d1e',false)+mark(added,'#006259',true);
   el('inspect').onclick=()=>{draw(r,r.clock+i);el('test').scrollIntoView()};
 }
 for(const i of new Set([...pairs,p-1])){
   const b=document.createElement('button');b.value=i;
   b.textContent=(i===p-1?'Wrap ':'Pair ')+num(i);b.onclick=()=>slide(i);buttons.append(b);
 }
 slider.oninput=()=>slide(+slider.value);
 el('back').onclick=()=>slide(+slider.value-1);el('forward').onclick=()=>slide(+slider.value+1);
 slide(pairs[0]??(wrap?p-1:0));
 const published=rows.indexOf(r)<62,file=(published?'Short62/':'Short38/')+r.rule+'.lean';
 const src=document.createElement(published?'a':'code');src.textContent=file;
 if(published)src.href='https://github.com/lcww1/turmite-lean-interop/blob/75684c05b1b7bfb4475367bf535b5b88574156b7/studies/atlas-cohort/'+file;
 el('facts').append(' · ',src);
 for(const b of el('examples').children)b.setAttribute('aria-pressed',b.value===r.rule);
}
"""

def build(short38=NEW):
    old = (HERE/'short62-verified.csv').read_text()
    new = Path(short38).read_text()
    combined = old.rstrip()+'\n'+new.split('\n',1)[1]
    rows = list(csv.DictReader(StringIO(combined)))
    if (old.splitlines()[0]!=new.splitlines()[0] or len(old.splitlines())!=63 or
            len(rows)!=100 or len({r['rule'] for r in rows})!=100 or
            not re.fullmatch(r'[a-zA-Z0-9_,\n-]+',combined)):
        raise ValueError('Expected 62 and 38 distinct proof records with the same fields')
    for i,r in enumerate(rows):
        proof = HERE/('Short62' if i<62 else 'Short38')/(r['rule']+'.lean')
        if not proof.is_file() or r['primitive']!='1' or r['outcome']!='flexible':
            raise ValueError('Unexpected case '+r['rule'])
    stats = (sum(int(r['box_runs']) for r in rows),sum(int(r['run_bound']) for r in rows),
             sum(r['contains_previous']=='false' for r in rows),sum(r['delay']=='0' for r in rows),
             max(int(r['delay']) for r in rows))
    if stats!=(1666,1716,41,21,1756):
        raise ValueError('Window census changed')
    html = (HERE/'short62.html').read_text()
    def put(a,b):
        nonlocal html
        if html.count(a)!=1:
            raise ValueError('Template changed near '+a[:55])
        html = html.replace(a,b)
    put(old,combined)
    put('</style>',STYLE+'</style>')
    put('<title>When does the rectangle work?', '<title>Sliding the highway window')
    put('Filter the 62 rules','Filter the 100 rules')
    put('first offset ','least alternative phase ')
    put(html[html.index(" el('runs').textContent="):html.index(" const slider=el('slider');")],
        """ el('runs').textContent='There are '+r.box_runs+' runs in the first period of starts. '+
   (inside(r)?'The wrap leaves the bound of '+r.run_bound+' unchanged.':
    'The wrap lowers the bound from '+r.run_bound+' to '+(r.run_bound-1)+'.')+
   (paired(r)?' Paired changes account for the remaining difference.':'');
""")
    put(html[html.index('62 proofs from blank'):html.index('</header>')],'''100 primitive rules from blank</div>
<h1>When do two edges move together?</h1>
<p>Slide a box along the ant’s path. Each run groups consecutive starts with the same tight box.
Two rules fall two runs short of the general bound. Compare their edge changes.</p>
<nav id="examples" aria-label="Two ways to miss the bound by two">
<button value="LLLRRRLLLLRRLLRL">Two pairs · 4 and 362</button>
<button value="LLRRLRLRRLL">Pair 32 + wrap 45</button></nav>''')
    put('<div class="figure">',PANEL+'<div class="figure">')
    put('The initial 13 have at most 1,000 replay moves. All 62 have at most 5,000.',
        'Among these 100 primitive rules, 21 pass at the observation onset. Wrap counts a change at the last offset.')
    put('<th>Delay &nbsp; / &nbsp; 553','<th>Runs</th><th>Wrap</th><th>Pairs</th><th>Delay &nbsp; / &nbsp; 1,756')
    put('r.pose,r.clock,r.rectangle].map','r.pose,r.clock,r.rectangle,r.box_runs,+!inside(r),paired(r)].map')
    put('100*r.delay/553','100*r.delay/1756')
    put(html[html.index('const groups='):html.index('let selected,group;')],GROUPS+SLIDE)
    put('draw(r,r.delay?r.rectangle-1:r.clock);','draw(r,r.delay?r.rectangle-1:r.clock);inspectWindows(r);')
    put("choose(0,'LLRRRLRLRLRLLLRL');","""for(const btn of el('examples').children)
 btn.onclick=()=>{el('filter').value=0;choose(0,btn.value)};
choose(0,el('examples').firstElementChild.value);""")
    return html

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--short38',type=Path,default=NEW)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    args.output.write_text(build(args.short38))
