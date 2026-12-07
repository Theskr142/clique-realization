
"use strict";
function optimize(z, w) {
 const q=w.length;
 if(!Number.isSafeInteger(z)||q===0||z<q||w.some(x=>!Number.isSafeInteger(x)||x<0||x>Number.MAX_SAFE_INTEGER-z))
   throw new RangeError("Require q≥1, q≤z, and nonnegative weights with safe integer sums");
 // Binary-search the water level using BigInts to avoid precision loss in summations.
 const W=w.map(BigInt), Z=BigInt(z);
 let lo= -W.reduce((m,x)=>x>m?x:m,0n), hi=Z+1n;
 const base=(x,t)=>x+t>=1n?x+t:1n;
 function enough(t){return W.reduce((s,x)=>s+base(x,t),0n)<=Z;}
 while(hi-lo>1n){const t=lo+(hi-lo)/2n;if(enough(t))lo=t;else hi=t;}
 const a=W.map(x=>base(x,lo));
 let left=Z-a.reduce((s,x)=>s+x,0n);
 for(let i=0;i<q&&left>0n;i++)if(W[i]+lo>=1n){a[i]++;left--;}
 if(left)throw Error("inconsistent level");
 return a.map(Number);
}
function cost(a,w){return a.reduce((s,x,i)=>s+(BigInt(x)-BigInt(w[i]))**2n,0n);}
function exhaustive(z,q,fn,prefix=[]){
 if(q===1){fn(prefix.concat(z));return;}
 for(let x=1;x<=z-q+1;x++)exhaustive(z-x,q-1,fn,prefix.concat(x));
}
let count=0, bruteComparisons=0;
for(let q=1;q<=4;q++){
 for(let code=0;code<5**q;code++){
  let c=code;
  const w=Array.from({length:q},()=>{const x=c%5;c=Math.floor(c/5);return x;});
  for(let z=q;z<=18;z++){
   let a=optimize(z,w), v=cost(a,w);
   if(a.reduce((s,x)=>s+x,0)!==z||a.some(x=>x<1))throw Error("invalid sizes");
   exhaustive(z,q,b=>{if(cost(b,w)<v)throw Error(JSON.stringify({z,w,a,b}));bruteComparisons++;});
   count++;
  }
 }
}
let seed=3290102;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
for(let rep=0;rep<20000;rep++){
 const q=1+rand(50),z=q+rand(1000000000);
 const w=Array.from({length:q},()=>rand(1000000000));
 const a=optimize(z,w);
 if(a.reduce((s,x)=>s+x,0)!==z||a.some(x=>x<1))throw Error("invalid sizes");
 // Test the marginal optimality certificate rather than replaying billions of increments.
 const smallestAdd=Math.min(...a.map((x,i)=>x-w[i]));
 const largestLast=Math.max(-Infinity,...a.flatMap((x,i)=>x>1?[x-w[i]-1]:[]));
 if(largestLast>smallestAdd)throw Error("not certified");
}
console.log({count,bruteComparisons,largeCertificates:20000});
if(typeof module!=="undefined")module.exports={optimize};

