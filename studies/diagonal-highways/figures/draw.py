"""Regenerate the two vector figures with Python 3 and ReportLab."""
from collections import defaultdict
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

ROOT=Path(__file__).resolve().parent
ink, muted, teal, orange, line, soft, white = map(HexColor,
    ["#172D3F","#415A6A","#006B67","#AF421D","#BDD0D4","#EDF5F4","#FFFFFF"])
def make(name,w,h):
    c=canvas.Canvas(str(ROOT/name),pagesize=(w,h),invariant=1)
    c.setTitle(name.split('.')[0])
    return c
def text(c,x,y,s,size=9,color=ink,bold=False,align="center"):
    c.setFillColor(color)
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    {"left":c.drawString,"center":c.drawCentredString,"right":c.drawRightString}[align](x,y,s)
def stroke(c,x1,y1,x2,y2,color=line,width=.6):
    c.setStrokeColor(color);c.setLineWidth(width);c.line(x1,y1,x2,y2)

def patterns():
    c=make("patterns.pdf",456,104)
    labels=[("One mark",lambda q:q==4,"18"),("Every third site",lambda q:q%3==0,"54"),
            ("Square indices",lambda q:int(q**.5)**2==q,"None")]
    text(c,0,89,"MARKS",8,muted,True,"left")
    text(c,455,89,"LEAST LAG",8,muted,True,"right")
    for q in range(17): text(c,96+q*17.8,89,str(q),8,muted)
    stroke(c,0,82,456,82)
    for i,(label,marked,lag) in enumerate(labels):
        y=68-i*26.5
        text(c,0,y-3,label,9.7,ink,True,"left")
        text(c,455,y-3,lag,10,ink,True,"right")
        for q in range(17):
            x=96+q*17.8
            c.setFillColor(teal if marked(q) else white)
            c.setStrokeColor(teal if marked(q) else HexColor("#829FA9"))
            c.setLineWidth(.85)
            c.circle(x,y,4.1,stroke=1,fill=1)
    c.showPage(); c.save()

def walk():
    x=y=h=0; cells={}; pos=[]
    for t in range(92):
        z=(x,y); pos.append(z); a=cells.get(z,0)
        h=(h+(1 if "LLRLLR"[a]=="R" else -1))%4
        cells[z]=(a+1)%6
        x += (0,1,0,-1)[h]; y += (1,0,-1,0)[h]
    assert pos[55]==(2,-1) and pos[57]==pos[73]==(1,-2)
    assert all(pos[t+18]==(x-1,y-1) for t,(x,y) in enumerate(pos[:73]) if t>=38)
    c=make("visits.pdf",456,154)
    for q in (0,1):
        base=35+q*234
        start=55+18*q
        text(c,base-31,143,"BLOCK "+str(q),8,teal,True,"left")
        text(c,base+181,143,"Times %d to %d"%(start,start+17),9,ink,True,"right")
        def pt(z): return base+(z[0]+1+q)*54,105+(z[1]+1+q)*31
        for i in range(4):
            x=base+i*54; y=105-i*31
            stroke(c,x,9,x,111,line,.45)
            stroke(c,base-5,y,base+167,y,line,.45)
            text(c,x,122,str(i-1-q),8,muted)
            text(c,base-23,y-3,str(-1-q-i),8,muted)
        text(c,base-23,122,"y / x",7.5,muted,True)
        by=defaultdict(list)
        for t in range(start,start+18):
            by[pos[t]].append(t)
            stroke(c,*pt(pos[t]),*pt(pos[t+1]),HexColor("#699D9B"),1.8)
        for z,times in by.items():
            x,y=pt(z)
            chosen=z==(1,-2)
            label=",".join(map(str,times))
            w=[0,18,30,42,50][len(times)]
            c.setFillColor(orange if chosen else teal if times[0]==start else soft)
            c.setStrokeColor(orange if chosen else teal)
            c.setLineWidth(.7)
            c.roundRect(x-w/2,y-7,w,14,2.5,stroke=1,fill=1)
            text(c,x,y-2.9,label,8.2,white if chosen or times[0]==start else ink,True)
    stroke(c,227,2,227,151)
    c.showPage(); c.save()
if __name__=="__main__":
    patterns()
    walk()
