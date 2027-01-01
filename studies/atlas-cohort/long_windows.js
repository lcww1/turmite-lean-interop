// Use one dense tape and a queue of extrema for long periods. The
// bounds come from a first pass on the unbounded sparse tape. The
// canvas paints every departure, including return visits.
let savedLong;
function longTrace(r) {
  if (savedLong?.r===r) return savedLong;
  const p=r.period, end=2*p+r.delay, xs=new Int32Array(end),ys=new Int32Array(end);
  let x=0,y=0,h=0,l=0,b=0,e=0,n=0;
  const tape=new Map();
  let start;
  for(let i=0;i<r.clock+end;i++) {
    if(i===r.clock)start=new Map(tape);
    l=Math.min(l,x);b=Math.min(b,y);e=Math.max(e,x);n=Math.max(n,y);
    if(i>=r.clock){xs[i-r.clock]=x;ys[i-r.clock]=y}
    if(Math.abs(x)>=32768||Math.abs(y)>=32768)throw Error('Coordinate range exceeded');
    const z=65536*x+y,v=tape.get(z)||0;
    if(v+1===r.rule.length)tape.delete(z);else tape.set(z,v+1);
    h=(h+(r.rule[v]==='L'?3:1))%4;x+=shifts[h][0];y+=shifts[h][1];
  }
  const width=e-l+1,size=width*(n-b+1);
  if(size>20000000)throw Error('Large frame');
  const seed=new Uint8Array(size),slot=(x,y)=>(y-b)*width+x-l;
  for(const [z,v] of start){const i=Math.round(z/65536);seed[slot(i,z-65536*i)]=v}
  function extrema(coord,sign) {
    const q=new Int32Array(end),res=new Int32Array(end-p+1);
    let a=0,u=0;
    for(let t=0;t<end;t++){
      while(a<u&&q[a]<=t-p)a++;
      while(a<u&&sign*coord[q[u-1]]<=sign*coord[t])u--;
      q[u++]=t;
      if(t>=p-1)res[t-p+1]=coord[q[a]];
    }
    return res;
  }
  const low=extrema(xs,-1),high=extrema(xs,1),base=extrema(ys,-1),top=extrema(ys,1);
  const box=i=>[low[i],high[i],base[i],top[i]],point=i=>[xs[i],ys[i]];
  const pairs=[];
  let runs=1,wrap=0;
  for(let i=0;i<p;i++){
    const changes=Number(low[i]!==low[i+1])+Number(high[i]!==high[i+1])+
      Number(base[i]!==base[i+1])+Number(top[i]!==top[i+1]);
    if(changes>2)throw Error('Inconsistent bounds');
    if(changes===2)pairs.push(i);
    if(i===p-1)wrap=Number(changes>0);else if(changes)runs++;
  }
  function frame(s) {
    const i=s-r.clock;
    if(i<0||i>end-p)throw Error('Out of range');
    const [w,E,B,N]=box(i),dx=r.dx,dy=r.dy,field=seed.slice(),clashes=[];
    const advance=(a,c)=>{for(let k=a;k<c;k++){const j=slot(xs[k],ys[k]);field[j]=(field[j]+1)%r.rule.length}};
    advance(0,i);const left=field.slice();advance(i,i+p);
    const read=(t,x,y)=>x<l||x>e||y<b||y>n?0:t[slot(x,y)];
    for(let u=Math.min(l,l-dx);u<=Math.max(e,e-dx);u++){
      for(let v=Math.min(b,b-dy);v<=Math.max(n,n-dy);v++){
        const a=read(left,u,v),c=read(field,u+dx,v+dy);
        if(a===c)continue;
        let k=0,x=u,y=v;
        while((dx>0?x>E:dx<0&&x<w)||(dy>0?y>N:dy<0&&y<B)){x-=dx;y-=dy;k++}
        if(x>=w&&x<=E&&y>=B&&y<=N)clashes.push({u,v,a,c,i:x,j:y,k});
      }
    }
    if((s<r.rectangle)!==!!clashes.length)throw Error('Wide replay disagreement');
    return {w,e:E,b:B,n:N,clashes,path:{0:point(i),raster:paint(i,p)}};
  }
  function paint(i,count) {
    const [w,E,B,N]=box(i),canvas=document.createElement('canvas');
    const cx=canvas.getContext('2d'),width=E-w+3,height=N-B+3;
    canvas.width=2*width;canvas.height=2*height;
    cx.fillStyle='#30887d';
    for(let k=i;k<i+count;k++)cx.fillRect(2*(xs[k]-w+1),2*(N-ys[k]+1),2,2);
    return '<image x="'+(w-1.5)+'" y="'+(-N-1.5)+'" width="'+width+'" height="'+height+'" href="'+canvas.toDataURL()+'"/>';
  }
  return savedLong={r,point,box,pairs,runs,wrap,frame,paint};
}
function longCase(r){return r.period>50000||r.clock>5000000}
function boxesFor(r){
  if(longCase(r))return longTrace(r);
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
  const paint=(i,count)=>'<polyline fill="none" stroke="#618b84" opacity=".68" stroke-width=".13" points="'+
    points.slice(i,i+count).map(([x,y])=>x+','+(-y)).join(' ')+'"/>';
  return {point:i=>points[i],box:i=>boxes[i],runs,wrap,pairs,paint};
}
