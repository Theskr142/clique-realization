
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
const tCheck=[];
for(let r=3;r<=7;r++)for(let h=0;h<=4;h++)for(let z=0;z<=10;z++){
 const n=r*h+z;
 const t=Array.from({length:n},(_,i)=> +(i<h*r)).reverse();
 const [a,b]=interval(r,t);
 for(const m of new Set([a,(a+b)>>1,b])){
  verify(r,t,realize(r,t,m),m);tCheck.push([n,r]);
 }
 if(realize(r,t,b+1)!==null||realize(r,t,a-1)!==null)throw Error("outside interval");
}
console.log({witnesses:tCheck.length,largest:Math.max(...tCheck.map(x=>x[0]))});
if (typeof module !== "undefined") module.exports={interval,realize};

