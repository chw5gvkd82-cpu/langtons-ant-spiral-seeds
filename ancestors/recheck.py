from verify import *
import subprocess,os,re
if not __debug__:raise SystemExit('Use Python without -O')
files=["s7-42x52-385-17542.json","s9-42x46-487-18487.json","s6-42x50-411-16856.json","s8-43x50-452-18293.json"]
def main():
 for f in files:
  info=check(root/f,100)
  print(info,flush=True)
  L,R,B,T=info['limits']
  board={complex(x+L,T-y) for y,row in enumerate((root/('board'+str(info['count'])+'.txt')).read_text().splitlines()) for x,z in enumerate(row) if z=='X'}
  assert board=={complex(*q) for q in json.loads((root/f).read_text())['black']}
  if info['count'] in (385,487):
   data=(root.parent/'reference/lean'/('Spiral'+str(info['count'])+'x'+str(info['steps'])+'Data.lean')).read_text(encoding='utf8')
   mask=int(re.search(r'smallMask : Nat := (0x[0-9a-f]+)',data).group(1),16)
   assert mask==sum(1<<((int(z.imag)+50)*101+int(z.real)+50) for z in board)
 s=json.loads((root/files[0]).read_text())
 b={complex(*q) for q in s['black']}
 original={complex(*q) for q in json.loads((root.parent/'seed.json').read_text())['black']}
 p,h=7-15j,1j
 for i in range(2299):p,h=step(b,p,h)
 assert p==-1+24j and h==-1 and original<=b and len(b-original)==130
 a=original.copy();q=p;g=h
 for i in range(15243):
  assert (p,h,p in b)==(q,g,q in a)
  p,h=step(b,p,h);q,g=step(a,q,g)
 print('PASS: 385 to 466 trajectory and 4 closure checks')
 if '--lean' not in sys.argv:return
 os.chdir(root.parent/'reference/lean')
 subprocess.run(['lake','build','Corner.Main','Corner.WhiteStart'],check=True)
 for n in ['Spiral385x17542','Spiral487x18487']:
  flags=['lake','env','lean','-s262144','-j1','--trust=0','-DautoImplicit=false']
  subprocess.run(flags+['-o','.lake/build/lib/lean/'+n+'Data.olean',n+'Data.lean'],check=True)
  log=subprocess.check_output(flags+[n+'.lean']).decode('utf8')
  print(log)
  deps=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log)
  assert len(deps)>=3 and all(set(x.split(', ')) <= {'propext','Classical.choice','Quot.sound'} for x in deps)
 print('PASS: Lean')
if __name__=='__main__':main()
