
"use strict";
const C2=n=>n*(n-1)/2;
function turan(z,k) {
 let small=Math.floor(z/k), large=z%k;
 return C2(z)-large*C2(small+1)-(k-large)*C2(small);
}
function interval(r,t) {
 if(!Number.isInteger(r)||r<3||t.some(x=>x!==0&&x!==1))throw Error("r >= 3 and binary counts required");
 const count=t.reduce((a,b)=>a+b,0), z=t.length-count;
 if(count%r)return null;
 const h=count/r, min=h*C2(r);
 return [min,min+r*(r-2)*C2(h)+h*z*(r-2)+turan(z,r-1)];
}
function realize(r,t,m){
 const range=interval(r,t);
 if(!range||!Number.isSafeInteger(m)||m<range[0]||m>range[1])return null;
 const n=t.length, labels=Array(n), remainder=Array(n);
 let p=0,z=0;
 for(let i=0;i<n;i++){if(t[i])labels[i]=p++;else remainder[i]=z++;}
 const core=[], other=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if(t[i]&&t[j]){
   const x=labels[i],y=labels[j],a=x%r,b=y%r;
   if(Math.floor(x/r)===Math.floor(y/r))core.push([i,j]);
   else if(a!==b && (r+b-a)%r!==r-1)other.push([i,j]);
  }else if(!t[i]&&!t[j]){
   if(remainder[i]%(r-1)!==remainder[j]%(r-1))other.push([i,j]);
  }else{
   const c=labels[t[i]?i:j]%r, group=remainder[t[i]?j:i]%(r-1);
   if(c<r-1&&c!==group)other.push([i,j]);
  }
 }
 if(core.length!==range[0]||core.length+other.length!==range[1])throw Error("edge formula mismatch");
 return core.concat(other.slice(0,m-core.length));
}
function verify(r,t,E,m){
 if(!E||E.length!==m)throw Error("edge count");
 const n=t.length,D=Array.from({length:n},()=>new Uint8Array(n)),got=Array(n).fill(0);
 for(const [a,b] of E){if(a<0||b>=n||b<=a||D[a][b])throw Error("invalid edge");D[a][b]=D[b][a]=1;}
 function walk(next,cl){
  if(cl.length===r){for(const i of cl)got[i]++;return;}
  for(let p=0;p<=next.length-(r-cl.length);p++)walk(next.slice(p+1).filter(x=>D[next[p]][x]),cl.concat(next[p]));
 }
 walk(Array.from({length:n},(_,i)=>i),[]);
 if(t.some((x,i)=>x!==got[i]))throw Error(JSON.stringify({r,t,got}));
}

let checked=0, profiles=0;
for(let n=0;n<=7;n++){
 const ids=Array.from({length:n},()=>Array(n).fill(-1));let d=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ids[i][j]=d++;
 const N=1<<d, pop=new Uint8Array(N);
 for(let i=1;i<N;i++)pop[i]=pop[i>>1]+(i&1);
 for(let r=3;r<=Math.max(3,n);r++){
  const byP=new Uint32Array(1<<n), group=[];
  for(let vm=0;vm<1<<n;vm++)if(pop[vm]===r){
    let req=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((vm&(1<<i))&&(vm&(1<<j)))req|=1<<ids[i][j];
    group.push([vm,req]);
  }
  for(let e=0;e<N;e++){
    let used=0, valid=true;
    for(const [vm,req] of group)if((e&req)===req){if(vm&used){valid=false;break;}used|=vm;}
    if(valid)byP[used]|=1<<pop[e];
  }
  for(let vm=0;vm<1<<n;vm++){
    const t=Array.from({length:n},(_,i)=>(vm>>>i)&1);
    const m=interval(r,t);
    let ex=0;
    if(m)for(let e=m[0];e<=m[1];e++)ex|=1<<e;
    if(ex!==byP[vm])throw Error(JSON.stringify({n,r,vm,ex,actual:byP[vm]}));
    profiles++;
  }
  checked+=N;
 }
}
console.log({checked,profiles});
