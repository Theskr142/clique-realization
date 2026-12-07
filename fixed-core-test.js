
function test(G){
 const n=G.length,N=3*n;
 let H=Array.from({length:N},()=>Array(N).fill(false));
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
  const p=Math.floor(i/3),q=Math.floor(j/3);
  H[i][j]=H[j][i]=(p===q)||(i%3===j%3&&G[p][q]);
 }
 const t=Array(N).fill(0);
 for(let i=0;i<N;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(H[i][j]&&H[i][k]&&H[j][k]){t[i]++;t[j]++;t[k]++;}
 if(t.some(x=>x!==1))throw Error("extra triangle");
 function ind(xs){
  if(!xs.length)return 0;
  const [v,...rest]=xs;
  return Math.max(ind(rest),1+ind(rest.filter(w=>!H[v][w])));
 }
 function can(colors=[]){
  if(colors.length===n)return true;
  for(let c=0;c<3;c++)if(!colors.some((x,i)=>x===c&&G[colors.length][i])&&can(colors.concat(c)))return true;
  return false;
 }
 const alpha=ind(Array.from({length:N},(_,i)=>i));
 if((alpha===n)!==can())throw Error("colorability mismatch");
 return alpha;
}
let valid=0;
for(let n=0;n<=5;n++){
 const e=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)e.push([i,j]);
 for(let b=0;b<2**e.length;b++){
 const G=Array.from({length:n},()=>Array(n).fill(false));
 e.forEach(([i,j],k)=>G[i][j]=G[j][i]=!!(b&(1<<k)));
 let triangle=false;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(G[i][j]&&G[i][k]&&G[j][k])triangle=true;
 if(!triangle){test(G);valid++;}
 }
}
const G=Array.from({length:11},()=>Array(11).fill(false));
const add=(i,j)=>G[i][j]=G[j][i]=true;
for(let i=0;i<5;i++){const j=(i+1)%5;add(i,j);add(i+5,j);add(j+5,i);add(i+5,10);}
const negative=test(G);
if(negative!==10)throw Error("unexpected negative example");
console.log({valid,negative});

