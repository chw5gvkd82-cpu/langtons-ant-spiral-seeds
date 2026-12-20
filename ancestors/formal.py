from verify import *
import os,subprocess
src=root.parent/'reference'/'lean'
def formal(file):
 report=check(file)
 s=json.loads(file.read_text())
 a=set(map(tuple,s['black']))
 x,y=s['pos'];d=s['heading'];u,v=[(0,1),(1,0),(0,-1),(-1,0)][d]
 L,R,B,T=report['limits']
 assert L<=x<=R and B<=y<=T
 def mask(points):
  points=list(points)
  assert all(abs(i)<=50 and abs(j)<=50 for i,j in points)
  return hex(sum(1<<((j+50)*101+i+50) for i,j in points))
 start=mask(a)
 new,_=run(s)
 S=new^ref
 while not set(map(f,S))<=S:S.update(list(map(f,S)))
 def cm(z):return mask((int(q.real),int(q.imag)) for q in z)
 code=(src/'Seed466.lean').read_text(encoding='utf8')
 name='Spiral'+str(len(a))+'x'+str(s['steps'])
 import re
 for key,val in [('smallMask',start),('endMask',cm(new)),('guardMask',cm(S))]:
  code=re.sub('def '+key+' : Nat := .*','def '+key+' : Nat := '+val,code)
 code=code.replace('((-1,24),(-1,0))',str(((x,y),(u,v))))
 code=code.replace('end Reduced','''theorem bounds : (sites smallMask).all (fun z => decide
   ('''+str(L)+''' ≤ z.1 ∧ z.1 ≤ '''+str(R)+''' ∧ '''+str(B)+''' ≤ z.2 ∧ z.2 ≤ '''+str(T)+''')) = true := by decide +kernel
#print axioms bounds
end Reduced''')
 proof=(src/'Reduced.lean').read_text(encoding='utf8').replace('import Seed466','import '+name+'Data')
 # Map the incoming vector to north, then translate to paper coordinates.
 rx,ry=[('z.1','z.2'),('-z.2','z.1'),('-z.1','-z.2'),('z.2','-z.1')][d]
 dx,dy=[(x,y),(-y,x),(-x,-y),(y,-x)][d]
 proof=proof.replace('-- Rotate west to north and translate (-1,24) to the physical origin.','-- Normalize initial pose to north at physical origin.')
 proof=proof.replace('(z.2-32,39-z.1)',f'({rx} - ({dx+8}), {ry} + ({40-dy}))').replace('(p.2.2,-p.2.1)',f'({rx},{ry})'.replace('z.','p.2.'))
 print(name,report,flush=True)
 for part,content in [('Data',code),('',proof)]:
  content=content.replace('Reduced',name).replace(' = 466',' = '+str(len(a))).replace('counterexample466','counterexample'+str(len(a))).replace(' 15243 ',' '+str(s['steps'])+' ').replace('(15243+','('+str(s['steps'])+'+').replace('⟨15243+','⟨'+str(s['steps'])+'+')
  fn=name+part+'.lean'
  (src/fn).write_text(content,encoding='utf8')
  args=['lake','env','lean','-s262144','-j1','--trust=0','-DautoImplicit=false']
  if part:args+=['-o','.lake/build/lib/lean/'+name+'Data.olean']
  with (root/(name+part+'.log')).open('wb') as out:subprocess.run(args+[fn],cwd=src,stdout=out,stderr=subprocess.STDOUT,check=True)
if __name__=='__main__':formal(root/sys.argv[1])
