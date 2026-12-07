// Reference implementation and tests. Execute with Node.js.

function combos(n, r) {
 const out=[], stack=[];
 function dfs(a){if(stack.length===r){out.push(stack.slice());return;}
 for(let i=a;i<=n-(r-stack.length);i++){stack.push(i);dfs(i+1);stack.pop();}}
 dfs(0);return out;
}
function profile(g,n,r){
 const out=Array(n).fill(0), sets=combos(n,r);
 for(const s of sets)if(s.every((i,l)=>s.slice(l+1).every(j=>g[i][j])))for(const i of s)out[i]++;
 return out;
}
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

function extension(H,z,r) {
 const k=H.length;
 if(z===0)return {size:0, masks:[], counts:[]};
 if(r===3)return triangleExtension(H,z);
 let max=-1, best;
 for(let q=1;q<=Math.min(z,r-1);q++){
  const types=Array(q).fill(0), maxMask=2**k;
  const mixed=combos(k+q,r).filter(s=>s.at(-1)>=k);
  const adj=(i,j)=>j<k?H[i][j]:i>=k?1:((types[j-k]>>>i)&1);
  function dfs(l,lower){
   if(l!==q){for(let mask=lower;mask<maxMask;mask++){types[l]=mask;dfs(l+1,mask);}return;}
   if(mixed.some(s=>s.every((i,t)=>s.slice(t+1).every(j=>adj(i,j)))))return;
   const weight=types.map(mask=>mask.toString(2).replace(/0/g,"").length);
   const a=optimize(z,weight);
   let S=0;for(let i=0;i<q;i++){S+=a[i]*weight[i];for(let j=0;j<i;j++)S+=a[i]*a[j];}
   if(S>max){max=S;best=[types.slice(),a];}
  }
  dfs(0,0);
 }
 return {size:max, masks:best[0], counts:best[1]};
}
function triangleExtension(H,z){
 const k=H.length, ind=[], weights=[];
 for(let m=0;m<2**k;m++){
  const I=[];for(let i=0;i<k;i++)if((m>>>i)&1)I.push(i);
  if(I.every((i,l)=>I.slice(l+1).every(j=>!H[i][j]))){ind.push(m);weights[m]=I.length;}
 }
 let max=-1,best;
 for(const s of ind){
  const complement=(2**k-1)^s;
  for(let t=complement;;t=(t-1)&complement){
   if(weights[t]!==undefined){
    const a=Math.max(0,Math.min(z,Math.floor((z+weights[s]-weights[t])/2))),b=z-a;
    const v=a*b+a*weights[s]+b*weights[t];
    if(v>max){max=v;best=[[s,t],[a,b]];}
   }
   if(t===0)break;
  }
 }
 return {size:max, masks:best[0], counts:best[1]};
}
function build(k,size,masks,counts){
 const extra=[], cls=[]; counts.forEach((a,i)=>{for(let j=0;j<a;j++)cls.push(i);});
 for(let i=0;i<cls.length;i++){
   for(let h=0;h<k;h++)if((masks[cls[i]]>>>h)&1)extra.push([h,k+i]);
   for(let j=i+1;j<cls.length;j++)if(cls[i]!==cls[j])extra.push([k+i,k+j]);
 }
 if(extra.length!==size)throw Error("internal edge count");
 return {size,extra};
}
function solve(t,m,r=3){
 const n=t.length,P=[],U=[];
 if(m<0||m>n*(n-1)/2||t.some(x=>x<0||!Number.isSafeInteger(x)))return null;
 for(let i=0;i<n;i++)(t[i]>0?P:U).push(i);
 const k=P.length,z=U.length;
 if(!Number.isSafeInteger(m)||!Number.isSafeInteger(r)||r<3)throw new RangeError('integer m and r >= 3 required');
 if(k>30)throw new RangeError('reference implementation uses <= 30 core bit positions');
 if(k>0&&k<r)return null;
 const pairs=combos(k,2), sets=combos(k,r);
 const H=Array.from({length:k},()=>new Uint8Array(k)), selected=[];
 function dfs(i){
  if(selected.length>m)return null;
  if(i===pairs.length){
   const p=Array(k).fill(0);
   for(const s of sets)if(s.every((x,l)=>s.slice(l+1).every(y=>H[x][y])))for(const x of s)p[x]++;
   if(p.some((c,j)=>c!==t[P[j]]))return null;
   const {size,masks,counts}=extension(H,z,r);
   if(m-selected.length>size)return null;
   const {extra}=build(k,size,masks,counts), map=P.concat(U);
   return selected.concat(extra.slice(0,m-selected.length)).map(([v,w])=>[map[v],map[w]].sort((a,b)=>a-b));
  }
  const skip=dfs(i+1);
  if(skip!==null)return skip;
  const [v,w]=pairs[i];H[v][w]=H[w][v]=1;selected.push(pairs[i]);
  const yes=dfs(i+1);selected.pop();H[v][w]=H[w][v]=0;return yes;
 }
 return dfs(0);
}

function adj(n,E){
 const a=Array.from({length:n},()=>new Uint8Array(n));
 for(const [x,y] of E){
  if(x<0||y>=n||x>=y||a[x][y])throw Error("bad edge");
  a[x][y]=a[y][x]=1;
 }
 return a;
}
function verify(t,m,r,E){
 if(!E||E.length!==m||profile(adj(t.length,E),t.length,r).some((x,i)=>x!==t[i]))
  throw Error(JSON.stringify({t,m,r,E}));
}
module.exports = { solve, profile, verify };

if (require.main === module) {
let nChecks=0;
for(let n=0;n<=5;n++){
 const e=combos(n,2), g=[];
 for(let m=0;m<1<<e.length;m++){let E=e.filter((_,i)=>(m>>>i)&1);g.push({E,A:adj(n,E)});}
 for(const r of [3,4,5]){
  const cases=new Map();
  for(const {E,A} of g){const t=profile(A,n,r),key=t.join(",");if(!cases.has(key))cases.set(key,{t,ms:new Set()});cases.get(key).ms.add(E.length);}
  for(const {t,ms} of cases.values())for(let m=0;m<=e.length;m++){
   const E=solve(t,m,r);
   if(ms.has(m))verify(t,m,r,E);
   else if(E!==null)throw Error("false positive");
   nChecks++;
  }
 }
}
let seed=548921;
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;}
let random=0;
for(const r of [3,4,5])for(let run=0;run<65;run++){
 const k=r+(run%3===0&&r<5?1:0),z=(run%4===0)?12:1+run%6,n=k+z;
 const perm=Array.from({length:n},(_,i)=>i);
 for(let i=n-1;i>0;i--){const j=Math.floor(rand()*(i+1));[perm[i],perm[j]]=[perm[j],perm[i]];}
 const e=combos(n,2);
 const p=rand();
 const E=e.filter(([i,j])=>(j<k&&rand()<p)||(j>=k&&rand()<0.24)).map(([i,j])=>[perm[i],perm[j]].sort((a,b)=>a-b));
 const t=profile(adj(n,E),n,r);
 if(t.filter(x=>x>0).length>k)continue;
 verify(t,E.length,r,solve(t,E.length,r));random++;
}
console.log({nChecks,random});

}
