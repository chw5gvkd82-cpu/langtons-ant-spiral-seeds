import json,sys
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
ref={complex(x-38,46-y) for y,row in enumerate((root.parent/'reference/board.txt').read_text().splitlines()) for x,z in enumerate(row) if z=='X'}
def step(b,p,h):
 h*=1j if p in b else -1j
 b.symmetric_difference_update([p])
 return p+h,h
def f(z):return z+(2 if z.real<0 else -2)+(2j if z.imag<0 else -2j)
def run(s):
 b={complex(*xy) for xy in s['black']}
 assert len(b)==len(s['black'])
 p=complex(*s['pos']);h=(-1j)**s['heading']*1j
 path=[]
 for i in range(s['steps']):
  path.append(p in b)
  p,h=step(b,p,h)
 assert p==-8+40j and h==1j
 return b,path[::-1]
orig=run(json.loads((root.parent/'seed.json').read_text()))[1]
def check(file,laps=1):
 s=json.loads(file.read_text())
 a={complex(*xy) for xy in s['black']}
 xs=[int(q.real) for q in a];ys=[int(q.imag) for q in a]
 w=max(xs)-min(xs)+1;hgt=max(ys)-min(ys)+1
 p=-8+40j;h=1j;q=p;g=h
 b,turns=run(s)
 diff=b^ref
 extra=len(b-ref);missing=len(ref-b)
 S=diff.copy()
 while not set(map(f,S))<=S:S.update(list(map(f,S)))
 first=set();r=ref.copy()
 for i in range(laps):
  for j in range(2488+128*i):
   if i==0:first.add(p)
   assert p==q and h==g and (p in b)==(q in r)
   p,h=step(b,p,h);q,g=step(r,q,g)
 assert not S&first and len(first)==1277
 cut=next((i for i,(l,m) in enumerate(zip(orig,turns)) if l!=m),min(len(turns),len(orig)))
 return dict(file=file.name,w=w,h=hgt,side=max(w,hgt),area=w*hgt,count=len(a),steps=s['steps'],extra=extra,missing=missing,closure=len(S),hits=len(S&first),shared=cut,pose=s['pos']+[s['heading']],limits=[min(xs),max(xs),min(ys),max(ys)])
if __name__=='__main__':
 files=[root/p for p in sys.argv[1:]] or list(root.glob('s*.json'))
 results=[check(p,100 if sys.argv[1:] else 1) for p in files]
 print('verified',len(results))
 if sys.argv[1:]:
  for r in results:print(r)
 else:
  for key in [('side','count'),('side','area'),('area','count'),('count','side')]:
   print(min(results,key=lambda r:tuple(r[k] for k in key)))
  print('466 predecessors',sum(r['shared']==15243 for r in results))
  (root/'scores.txt').write_text(json.dumps(results))
