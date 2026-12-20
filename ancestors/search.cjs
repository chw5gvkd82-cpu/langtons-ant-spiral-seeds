const {mask,ref,small,past,spiral,lap,K,X,Y,D,N,walk}=require('./base.cjs'),fs=require('fs')
let p=K(-8,40),d=0,c=741,t=0,seed=Number(process.argv[2]||1),id=seed
const board=mask.slice(),h=new Int32Array(256),w=new Int32Array(256),tr=new Int8Array(50000),old=new Int8Array(50000)
for(let k=0;k<board.length;k++)if(board[k]>0){h[k>>8]++;w[k&255]++}
let l=90,r=167,u=174,b=89,visits=0
function push(v){
 p-=D[d];let a=board[p];old[t]=a;tr[t++]=v
 if(a===v)throw Error('bad')
 board[p]=v;d=(d+3+2*v)&3
 let inc=v-(a===1),x=p&255,y=p>>8
 c+=inc;w[x]+=inc;h[y]+=inc
 if(x<l)l=x;if(x>r)r=x;if(y<b)b=y;if(y>u)u=y
 while(!h[u])u--;while(!h[b])b++;while(!w[l])l++;while(!w[r])r--
}
function undo(n){
 while(t>n){let a=old[--t],v=board[p],x=p&255,y=p>>8,inc=(a===1)-v
 board[p]=a;c+=inc;w[x]+=inc;h[y]+=inc
 if(x<l)l=x;if(x>r)r=x;if(y<b)b=y;if(y>u)u=y
 d=(d+1+2*v)&3;p+=D[d]}
 while(!h[u])u--;while(!h[b])b++;while(!w[l])l++;while(!w[r])r--
}
function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/4294967296}
let best=54e6+466,low=466,area=46*54,tm=Date.now()
function save(){
 let W=r-l+1,H=u-b+1,L=Math.max(W,H),score=1e6*L+c
 if(score>=best&&c>=low&&W*H>=area)return
 best=Math.min(best,score);area=Math.min(area,W*H);low=Math.min(low,c)
 const black=[]
 for(let k=0;k<board.length;k++)if(board[k]===1)black.push([X(k),Y(k)])
 if(black.length!==c)throw Error('count')
 console.log({W,H,c,t,x:X(p),y:Y(p),d,id,visits})
 fs.writeFileSync('s'+id+'-'+W+'x'+H+'-'+c+'-'+t+'.json',JSON.stringify({black,pos:[X(p),Y(p)],heading:d,steps:t}))
}
function run(){
 const path=id%2?past:spiral.slice(0,15311)
 for(let v of path)push(v)
 let rounds=+process.argv[3]||2000
 for(let n=t;n>=12200;n--){
 undo(n)
 if(board[p-D[d]]>=0&&n!=path.length)continue
 for(let j=0;j<rounds;j++){
 let bias=rand()*.85
 for(let k=0;k<3500&&c<620&&u-b<=60&&r-l<=58;k++){
 let a=board[p-D[d]]
 push(a<0?+(rand()<bias):1-a);visits++
 if(u-b<54&&r-l<54||c<low||(u-b+1)*(r-l+1)<area)save()
 }
 undo(n)
 }
 if(Date.now()-tm>55000)break
 }
 console.log(id,visits,best,low,area,Date.now()-tm)
}
run()
