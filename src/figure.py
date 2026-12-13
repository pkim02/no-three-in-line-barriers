"""Regenerate the README figure from the point set and route."""
from pathlib import Path
import csv
from html import escape
from itertools import combinations

root = Path(__file__).resolve().parents[1]
data = root/'data'
out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="512" viewBox="0 0 1080 512" role="img" aria-labelledby="title desc">',
       '<title id="title">Three blockers on the 17 by 17 square</title>',
       '<desc id="desc">The empty site at (2,2) is blocked by three disjoint pairs on a row, a column and an oblique line. A graph shows a legal route from 32 points down to 29 and up to 34.</desc>']
ink, blue, grey, white = '#102442','#19459d','#405874','#ffffff'
palette = ['#ffd257', '#57e4dc', '#ffa591']
def rect(x,y,w,h,fill,r=0):
    out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}"/>')
def circle(x,y,r,fill,edge='none',w=0):
    out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" stroke="{edge}" stroke-width="{w}"/>')
def line(p,q,col,w=1):
    out.append(f'<line x1="{p[0]}" y1="{p[1]}" x2="{q[0]}" y2="{q[1]}" stroke="{col}" stroke-width="{w}"/>')
def label(x,y,text,size=19,col=ink,bold=400,anchor='start',mono=False):
    font='Menlo,Consolas,monospace' if mono else 'Helvetica,Arial,sans-serif'
    out.append(f'<text x="{x}" y="{y}" fill="{col}" font-family="{font}" font-weight="{bold}" font-size="{size}" text-anchor="{anchor}">{escape(str(text))}</text>')
def xy(p):
    x,y=p
    return (58+25*x,454-25*y)
with (data/'start17.csv').open() as f:
    S=[(int(r['x']),int(r['y'])) for r in csv.DictReader(f)]
p=(2,2)
pairs=[(a,b) for a,b in combinations(S,2) if (a[0]-2)*(b[1]-2)==(a[1]-2)*(b[0]-2)]
pairs.sort(key=lambda e: 0 if e[0][1]==e[1][1] else 1 if e[0][0]==e[1][0] else 2)
if len(pairs)!=3: raise ValueError('pairs')
rect(0,0,1080,512,'#eef3fa',16)
rect(14,14,484,484,blue,12)
for i in range(17):
    x,y=xy((i,i))
    c='#7196d6' if not i%4 else '#4266ab'
    line((x,54),(x,454),c)
    line((58,y),(458,y),c)
    if not i%4:
        label(x,480,i,14,white,400,'middle',True)
        label(37,y+5,i,14,white,400,'middle',True)
colors={}
for i,(a,b) in enumerate(pairs):
    colors[a]=colors[b]=palette[i]
    e,_,f=sorted((p,a,b))
    line(xy(e),xy(f),palette[i],3.0)
for q in S:
    circle(*xy(q),7.4 if q in colors else 6.15,colors.get(q,white),blue,1.3)
circle(*xy(p),9,blue,white,2.5)
circle(*xy(p),3.5,palette[0])
label(538,61,'A 17 × 17 full square',20,blue,700)
label(538,114,'Why (2, 2) is blocked',36,ink,700)
for i,pair in enumerate(pairs):
    y=160+41*i
    line((547,y),(578,y),ink,5.5)
    line((547,y),(578,y),palette[i],4)
    for x in [547,578]: circle(x,y,6,palette[i],ink,1.1)
    label(603,y+6,str(pair[0])+'   '+str(pair[1]),18,ink,400,'start',True)
    label(1030,y+6,['Row','Column','Oblique'][i],18,grey,400,'end')
label(538,302,'Point count along a legal path',22,ink,700)
D=[32]
with (data/'moves17.csv').open() as f:
    for r in csv.DictReader(f): D.append(D[-1]+(1 if r['move']=='+' else -1))
def pt(i,v):return (583+13*i,435-(v-29)*19)
for k in [29,32,34]:
    x,y=pt(0,k)
    label(563,y+6,k,16,grey,400,'end',True)
    line((x,y),pt(34,k),'#c0cfe3',1.3)
for i in range(1,len(D)):line(pt(i-1,D[i-1]),pt(i,D[i]),blue,3)
for i,k in enumerate(D):
    if k==29 or i in (0,34):circle(*pt(i,k),4.8,palette[0] if k==29 else blue,ink,1)
for i,a in [(0,'Start'),(17,'Move 17'),(34,'End')]:
    label(pt(i,29)[0],471,a,16,grey,400,'middle',True)
out.append('</svg>')
(root/'docs'/'example.svg').write_text('\n'.join(out)+'\n')
