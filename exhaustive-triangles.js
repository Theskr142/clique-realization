function data(n) {
 const idx=Array.from({length:n},()=>Array(n).fill(-1)), ed=[], tri=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){idx[i][j]=idx[j][i]=ed.length;ed.push([i,j]);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
  tri.push([(1<<idx[i][j])|(1<<idx[i][k])|(1<<idx[j][k]),(1<<(4*i))+(1<<(4*j))+(1<<(4*k))]);
 }
 return {ed,tri};
}
function brute(n,pop) {
 const {ed,tri}=data(n), out=new Map();
 for(let g=0;g<(1<<ed.length);g++){
  let profile=0;
  for(const [mask,tag] of tri) if((g&mask)===mask)profile+=tag;
  out.set(profile,(out.get(profile)||0)|(1<<pop[g]));
 }
 return out;
}
function predict(n,pop) {
 const out=new Map(), coreCount=[];
 for(let pos=0;pos<1<<n;pos++){
  const verts=[];for(let i=0;i<n;i++)if(pos&(1<<i))verts.push(i);
  const k=verts.length, z=n-k;
  const {ed,tri}=data(k), good=new Uint8Array(1<<k);
  for(let h=0;h<1<<ed.length;h++){
   let p=0; for(const [mask,tag] of tri)if((h&mask)===mask)p+=tag;
   if(verts.some((v,i)=>!(p&(15<<(4*i)))))continue;
   let pp=0;for(let i=0;i<k;i++)pp|=((p>>>(4*i))&15)<<(4*verts[i]);
   const e=pop[h];let extra=0;
   if(z){
    const invalid=[];
    for(let l=0;l<ed.length;l++)if(h&(1<<l))invalid.push((1<<ed[l][0])|(1<<ed[l][1]));
    for(let s=0;s<1<<k;s++)good[s]=+invalid.every(mask=>(s&mask)!==mask);
    for(let s=0;s<1<<k;s++)if(good[s]){
     const rem=((1<<k)-1)^s;
     for(let t=rem;;t=(t-1)&rem){
      if(good[t])for(let a=0;a<=z;a++){
       const b=z-a;extra=Math.max(extra,a*b+a*pop[s]+b*pop[t]);
      }
      if(!t)break;
     }
    }
   }
   for(let m=e;m<=e+extra;m++)out.set(pp,(out.get(pp)||0)|(1<<m));
  }
 }
 return out;
}
const pop=new Uint8Array(1<<21);
for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
const counts=[];
for(let n=0;n<=7;n++){
 const A=brute(n,pop),B=predict(n,pop);
 if(A.size!==B.size)throw Error("size "+n);
 for(const [p,e] of A) if(e!==B.get(p))throw Error(JSON.stringify({n,p,e,got:B.get(p)}));
 counts.push([n,1<<(n*(n-1)/2),A.size]);
}
console.log(counts);
