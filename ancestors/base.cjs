const fs=require('fs'),N=256,O=128*N+128,D=[N,1,-N,-1],K=(x,y)=>O+y*N+x,X=p=>p%N-128,Y=p=>(p>>8)-128
function read(file,x,y){let a=new Int8Array(N*N);fs.readFileSync('../'+file,'utf8').trim().split(/\r?\n/).forEach((s,j)=>[...s].forEach((c,i)=>a[K(x+i,y-j)]=+(c=='X')));return a}
const ref=read('reference/board.txt',-38,46),small=read('board466.txt',-22,30)
function walk(a,p,d,n){let path=[],seen=new Set();while(n--){seen.add(p);path.push(a[p]);d=(d+1+2*a[p])%4;a[p]^=1;p+=D[d]}return {path,seen,p,d}}
const {path,seen}=walk(ref.slice(),K(-8,40),0,2488),v=path.slice(303,335),b=path.slice(0,303),a=path.slice(-651,-288)
const past=walk(small.slice(),K(-1,24),3,15243).path.reverse()
function lap(n){let r=Array(9-n).fill(v).flat();return b.concat(v,v,r,b,r,b,r,a,r).reverse()}
let spiral=Array.from({length:9},(_,i)=>lap(i+1)).flat()
const mask=new Int8Array(N*N).fill(-1)
for(let i=-85;i<=85;i++)for(let j=-85;j<=85;j++){
 let x=i,y=j
 for(let t=0;t<50;t++){if(seen.has(K(x,y))){mask[K(i,j)]=ref[K(i,j)];break}
 x+=x<0?2:-2;y+=y<0?2:-2}
}
module.exports={mask,ref,small,past,spiral,lap,K,X,Y,D,N,walk}
if(require.main===module){
 console.log('first diff',past.findIndex((v,i)=>v!=spiral[i]))
 let p=K(-8,40),d=0,c=741,i=0,fr=0
 for(let v of spiral){
 p-=D[d];let old=mask[p]
 if(i>14700&&(old<0||Y(p)>=30||i%50==0))console.log(i,X(p),Y(p),c,old<0?'*':'',v)
 if(old===v){console.log('conflict',i,X(p),Y(p),c);break}
 if(old<0)fr++;c+=v-(old==1);mask[p]=v;d=(d+3+2*v)%4;i++
 }
 console.log('choices',fr)
}
