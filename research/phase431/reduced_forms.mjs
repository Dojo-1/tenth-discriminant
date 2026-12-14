// Phase431 exhaustive finite reduced-form inventory
function formsAudit(){
const N=443491, fundamental=new Uint8Array(N+1), sf=new Uint8Array(N+1).fill(1);sf[0]=0;
for(let p=2;p*p<=N;p++)for(let n=p*p;n<=N;n+=p*p)sf[n]=0;
for(let d=3;d<=N;d++)fundamental[d]=+(d%4===3&&sf[d]===1||d%4===0&&(d/4%4===1||d/4%4===2)&&sf[d/4]===1);
const cnt=new Uint8Array(N+1);
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
let represented=0;
for(let a=1;3*a*a<=N;a++){
 for(let b=0;b<=a;b++){
 const g=gcd(a,b),hi=Math.floor((N+b*b)/(4*a));
 for(let c=a;c<=hi;c++){
 let d=4*a*c-b*b;
 if(!fundamental[d]||gcd(g,c)!==1)continue;
 const w=(b===0||b===a||a===c)?1:2;
 cnt[d]=Math.min(3,cnt[d]+w);
 represented++;
 }
 }
}
function direct(d){let count=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){if((b*b+d)%(4*a)!==0)continue;const c=(b*b+d)/(4*a);if(c<a||((Math.abs(b)===a||a===c)&&b<0))continue;if(gcd(gcd(a,Math.abs(b)),c)===1)count++}return count}
function fundDirect(d){function squarefree(n){for(let p=2;p*p<=n;p++)if(n%(p*p)===0)return false;return true}return d%4===3?squarefree(d):d%4===0&&(d/4%4===1||d/4%4===2)&&squarefree(d/4)}
let comparisons=0,one=[],two=[],counts={at663:0,at2235:0,at108063:0,at443491:0};
for(let d=3;d<=N;d++){if(d<=2235){if(!!fundamental[d]!==fundDirect(d))throw Error("fundamental");if(fundamental[d]){if(cnt[d]!==Math.min(3,direct(d)))throw Error("count");comparisons++}}if(!fundamental[d])continue;if(!cnt[d])throw Error("no forms");for(let [n,v] of Object.entries(counts))if(d<=Number(n.slice(2)))counts[n]++;if(cnt[d]===1)one.push(d);if(cnt[d]===2)two.push(d)}
if(one.some(d=>d>663)||two.some(d=>d>2235))throw Error("unexpected counterexample to small-strip conditional endpoints");
return {N,counts,represented,comparisons,one,two,scope:"Exact finite saturation of reduced primitive proper form counts at 3; classical form-class correspondence external; no exhaustive assertion beyond N."}
}
console.log(JSON.stringify(formsAudit(),null,2));
