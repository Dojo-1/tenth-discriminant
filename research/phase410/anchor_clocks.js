"use strict";
function anchorClocks410(){
 const P=10n**14n,N=64,Hs=[1,2,5,10,20,50,100],Mlist=[1,4,16,64];
 const check=(v,m)=>{if(!v)throw Error(m)};
 const max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
 function fd(a,b){check(b>0n,"denominator");return a>=0n?a/b:-((-a+b-1n)/b)}
 function cd(a,b){return -fd(-a,b)}
 function ml(a,b){return fd(a*b,P)}function mh(a,b){return cd(a*b,P)}
 function isqrt(x){check(x>=0n,"sqrt");if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 const pc=new Map();
 function power(n,d,k){n=BigInt(n);d=BigInt(d);check(n>0n&&d>0n,"positive power");if(k===0)return[P,P];if(k<0){[n,d]=[d,n];k=-k}
 let key=[n,d,k].join("/");if(pc.has(key))return pc.get(key);
 let q=16;while(k%2===0&&q%2===0){k/=2;q/=2}
 let a=n**BigInt(k)*P**BigInt(q),b=d**BigInt(k),z=a/b;
 for(let t=q;t>1;t/=2)z=isqrt(z);
 check(z**BigInt(q)*b<=a&&(z+1n)**BigInt(q)*b>a,"power bracket");
 let v=[z,z+1n];pc.set(key,v);return v}
 const gcdn=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a},mod=(a,p)=>((a%p)+p)%p;
 const fcache=new Map();function factors(n){if(fcache.has(n))return fcache.get(n);let m=n,out=[];for(let p=2;p*p<=m;p++){let k=0;while(m%p===0){k++;m/=p}if(k)out.push([p,k])}if(m>1)out.push([m,1]);fcache.set(n,out);return out}
 const squarefree=n=>factors(n).every(([p,k])=>k===1);
 function fundamental(D){return D!==0&&D!==1&&((mod(D,4)===1&&squarefree(Math.abs(D)))||(D%4===0&&[2,3].includes(mod(D/4,4))&&squarefree(Math.abs(D/4))))}
 function primeChi(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function chi(D,n){return factors(n).reduce((a,[p,k])=>a*primeChi(D,p)**k,1)}
 function formCount(d){let h=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcdn(gcdn(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))h++}return h}
 function genus(d){let D=-d,blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p);let ev=D/blocks.reduce((a,b)=>a*b,1);check([1,-4,8,-8].includes(ev),"prime discriminant block");if(ev!==1)blocks.push(ev);
 let fs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((a,b,j)=>mask&(1<<j)?a*b:a,1);if(u>1)fs.push([u,D/u])}
 const g=1<<Math.max(0,blocks.length-1);check(fs.length===g-1,"genus factor count");
 let sigs=[];for(let mask=0;mask<g;mask++){let bits=blocks.slice(0,-1).map((_,j)=>mask&(1<<j)?-1:1);bits.push(bits.reduce((a,b)=>a*b,1));sigs.push(fs.map(([u])=>blocks.reduce((a,b,j)=>u%Math.abs(b)===0?a*bits[j]:a,1)))}
 const key=v=>v.join(","),buckets=new Map(sigs.map(s=>[key(s),[]]));check(buckets.size===g,"distinct genus signatures");
 for(let n=1;n<=N;n++){let mult=1,sign=fs.map(()=>1);for(const [p,k] of factors(n)){let ch=primeChi(D,p);if(ch<0||(ch===0&&k>1)){mult=0;break}mult*=1+ch;for(let j=0;j<fs.length;j++){let [u,v]=fs[j],sg=(primeChi(u,p)+primeChi(v,p))/(1+ch);check(Math.abs(sg)===1,"prime genus sign");sign[j]*=sg**k}}
 if(mult){let row=buckets.get(key(sign));check(row!==undefined,"genus bucket");row.push([n,mult])}}
 const lists=sigs.map(s=>buckets.get(key(s)));
 const prefixes=lists.map(list=>{let ns=list.flatMap(([n,k])=>Array(k).fill(n)),i=Math.min(1,ns.length);while(i<ns.length&&4*ns[i-1]*ns[i]<d)i++;return ns.slice(0,i)});
 let capacity=g*Math.max(1,...prefixes.map(x=>x.length));
 for(let p=2;p<=N;p++)if(factors(p).length===1&&factors(p)[0][0]===p&&primeChi(D,p)===1){let e=fs.every(([u,v])=>primeChi(u,p)===1)?1:2,r=0,a=1;while(4*a<d){a*=p;r++}capacity=Math.max(capacity,g*Math.ceil(r/e))}
 return {g,fs,sigs,lists,prefixes,capacity};
 }
 const raySum=new Map();for(const M of Mlist){let sum=0n;for(let m=1;m<=M;m++)sum+=power(m,1,-28)[0];raySum.set(M,sum)}
 let zeta=0n;for(let n=1;n<=128;n++)zeta+=power(n,1,-28)[0];zeta+=fd(4n*power(129,1,-12)[0],3n);
 const normPow=Array.from({length:N+1},(_,n)=>n?power(n,1,-14)[0]:0n),normSqrt=Array.from({length:N+1},(_,n)=>n?power(n,1,-8)[1]:0n);
 const denoms=[...new Set([...Array.from({length:19},(_,k)=>2**k),...Mlist.map(M=>1+2*M)])].sort((a,b)=>a-b);
 const grids=denoms.map(den=>({den,dyadic:(den&(den-1))===0,Ts:power(1,den,14)[1],Te:power(den,1,2)[1],Tr:power(1,den,6)[1]}));
 function prepare(d){
 const G=genus(d),pref=cd(22n*power(d,1,-7)[1],7n),nullCost=cd(64n*pref,7n),root=power(d,4,4)[1],isq=power(d,1,-8)[1];
 const single=normPow.map((ray,n)=>{if(!n)return -nullCost;let best=-nullCost;
 for(const M of Mlist)best=max(best,ml(ray,raySum.get(M))-mh(nullCost,power(1+2*M,1,2)[1]));
 const a=cd(176n*isq,7n),b=power(BigInt(d)*100000n,4n*314159n*BigInt(n),2)[1],c=cd(4n*P,3n)+cd(2n*BigInt(n)*isq,7n);
 return max(best,ml(ray,zeta)-mh(mh(a,b),c));});
 const schedules=grids.map(({den,dyadic,Ts,Te,Tr})=>{
 const base=mh(pref,cd(8n*Ts,7n)+8n*Te),fullCoef=mh(mh(pref,root),cd(8n*Tr,3n));
 const costs=Mlist.map(M=>mh(pref,cd(16n*BigInt(M)*Ts,7n)));
 const gains=normPow.map((ray,n)=>{if(!n)return 0n;let best=0n;for(let j=0;j<Mlist.length;j++)best=max(best,ml(ray,raySum.get(Mlist[j]))-costs[j]);best=max(best,ml(ray,zeta)-mh(fullCoef,normSqrt[n]));return best});
 const bucket=G.lists.map(list=>list.reduce((a,[n,k])=>a+BigInt(k)*gains[n],0n));
 return {den,dyadic,base,gains,bucket};});
 for(let j=1;j<schedules.length;j++)for(let n=1;n<=N;n++)check(schedules[j].gains[n]>=schedules[j-1].gains[n],"monotone directed ray gain");
 const anchors=G.prefixes.map((ns,i)=>{const rest=new Map(G.lists[i]);for(const n of ns){check(rest.get(n)>0,"distinct ray accounting");rest.set(n,rest.get(n)-1)}
 return {ns,rest:[...rest].filter(([n,k])=>k>0).map(([n,k])=>({n,k:BigInt(k),eligible:ns.flatMap((a,j)=>4*n*a>=d?[j]:[])}))};});
 return {...G,pref,nullCost,single,schedules,anchors};
 }
 let evals=0,localSweeps=0,eligibilityRemovals=0,strictControls=0;
 function robust(G,j,m,useExclusion){
 const {ns,rest}=G.anchors[j],a=ns.length,free=m-a;
 check(free>=0,"anchor cap");const K=G.schedules.length,L=a+(free>0?1:0);
 const options=rest.map(x=>{let eligible=useExclusion?x.eligible.slice():ns.map((_,k)=>k);if(free>0)eligible.push(a);
 return {...x,eligible};});
 if(options.some(x=>x.eligible.length===0))return null;
 function score(v){evals++;let z=0n;for(let i=0;i<a;i++){let s=G.schedules[v[i]];z+=s.gains[ns[i]]-s.base}if(free>0)z-=BigInt(free)*G.schedules[v[a]].base;
 for(let x of options){let k=K-1;for(let i of x.eligible)k=Math.min(k,v[i]);z+=x.k*G.schedules[k].gains[x.n]}return z}
 // Two fixed seeds: individually optimized anchors, best common clock. All
 // evaluations are valid lower bounds; coordinate search need not be globally optimal.
 const own=ns.map(n=>{let k=0;for(let i=1;i<K;i++)if(G.schedules[i].gains[n]-G.schedules[i].base>G.schedules[k].gains[n]-G.schedules[k].base)k=i;return k});
 if(free>0)own.push(0);
 let common=0;for(let k=1;k<K;k++)if(G.schedules[k].bucket[j]-BigInt(m)*G.schedules[k].base>G.schedules[common].bucket[j]-BigInt(m)*G.schedules[common].base)common=k;
 let best=null,winning=[];
 for(const start of [own,Array(L).fill(common)]){let v=start.slice(),z=score(v);
 for(let pass=0;pass<3;pass++){let changed=false;localSweeps++;for(let i=0;i<L;i++){let old=v[i],idx=old,local=z;for(let k=0;k<K;k++){v[i]=k;let z1=score(v);if(z1>local){local=z1;idx=k}}v[i]=idx;if(idx!==old)changed=true;z=local}if(!changed)break}
 if(best===null||z>best){best=z;winning=v.slice()}}
 check(best!==null,"finite search");
 // On the SAME chosen clocks exclusion must never weaken the bound.
 if(useExclusion){let un=0n;for(let i=0;i<a;i++){let s=G.schedules[winning[i]];un+=s.gains[ns[i]]-s.base}if(free>0)un-=BigInt(free)*G.schedules[winning[a]].base;
 const k=Math.min(...winning);for(let x of options)un+=x.k*G.schedules[k].gains[x.n];check(best>=un,"matched eligibility monotonicity");strictControls++;if(best>un)eligibilityRemovals++}
 return {bound:best,clocks:winning.map(k=>G.schedules[k].den)};
 }
 const lcache=new Map();function lInterval(D,N0=512){
 if(lcache.has(D))return lcache.get(D);let q=Math.abs(D),period=Array.from({length:q},(_,i)=>chi(D,i+1)),A=0,mu=0;
 for(const v of period){mu+=A;A+=v}check(A===0,"nonprincipal period");
 let B=0,C=0;A=0;for(const v of period){B+=q*A-mu;C=Math.max(C,Math.abs(B));A+=v}check(B===0,"centered periodic primitive");
 let N=q*Math.ceil(N0/q),lo=0n,hi=0n;for(let n=1;n<=N;n++){let c=period[(n-1)%q];if(c){let [a,b]=power(n,1,-14);if(c===1){lo+=a;hi+=b}else{lo-=b;hi-=a}}}
 let [a,b]=power(N,1,-14);let tl=fd(BigInt(mu)*(mu>=0?a:b),BigInt(q)),tu=cd(BigInt(mu)*(mu>=0?b:a),BigInt(q));
 let err=cd(7n*BigInt(C)*power(N,1,-30)[1],8n*BigInt(q));
 let v=[lo+tl-err,hi+tu+err];lcache.set(D,v);return v}
 function times([a,b],[c,d]){let v=[a*c,a*d,b*c,b*d];return[fd(v.reduce(min),P),cd(v.reduce(max),P)]}
 function envelope(G,ell,moments){
 const base=ell.reduce((a,b)=>a+b,0n),residual=moments.map(([lo,hi],j)=>{let shift=ell.reduce((a,b,k)=>a+b*BigInt(G.sigs[k][j]),0n);return[lo-shift,hi-shift]});
 let single=0n;for(const[lo,hi]of residual)single=max(single,max(lo,-hi));
 let joint=single;for(const row of G.sigs){let v=row.reduce((a,c,j)=>a+(c===1?-residual[j][1]:residual[j][0]),0n);joint=max(joint,v)}return[base,base+joint]}
 let etaLo=0n,etaHi=0n;for(let n=1;n<=2048;n++){let[a,b]=power(n,1,-14);if(n%2){etaLo+=a;etaHi+=b}else{etaLo-=b;etaHi-=a}}etaHi+=power(2049,1,-14)[1];
 let[p2lo,p2hi]=power(2,1,2);check(p2lo>P,"eta denominator");const zetaS=[fd(-etaHi*P,p2lo-P),cd(-etaLo*P,p2hi-P)];
 const counts={fields:0,oldPacking:0,newPacking:0,envelopes:0,valid:0,rawAnchorGain:0,combinedGain:0,validGain:0,positive:0,globalIntervalChecks:0,exclusionGain:0};
 let best=null,bestValid=null,minGap=null,baselineWins=0;
 function record(x){return x?{...x,gain:String(x.gain),old:String(x.old),bound:String(x.bound),gainDecimal:Number(x.gain)/Number(P),oldDecimal:Number(x.old)/Number(P),boundDecimal:Number(x.bound)/Number(P)}:null}
 for(let d=5;d<=1000;d++){if(!fundamental(-d))continue;
 const G=prepare(d),h=formCount(d),mom=G.fs.map(([u,v])=>times(lInterval(u),lInterval(v)));check(h%G.g===0&&h>=G.capacity,"independent class number capacity");counts.fields++;
 const global=times(zetaS,lInterval(-d));
 for(const H of new Set([...Hs,h])){
 if(H<G.capacity){counts.oldPacking++;check(h>H,"old packing contradiction");continue}
 let m=Math.floor(H/G.g),M=BigInt(m);check(m>=1,"class bound");
 const baseline=G.prefixes.map(ns=>-M*G.nullCost+ns.reduce((a,n)=>a+G.single[n]+G.nullCost,0n));
 const oldCommon=G.lists.map((_,j)=>G.schedules.filter(s=>s.dyadic).reduce((b,c)=>max(b,c.bucket[j]-M*c.base),-M*G.nullCost));
 const oldMixed=baseline.map((x,j)=>max(x,oldCommon[j]));
 const anchored=G.lists.map((_,j)=>robust(G,j,m,true));
 if(anchored.some(x=>x===null)){counts.newPacking++;check(h>H,"new packing contradiction");continue}
 const noEx=G.lists.map((_,j)=>robust(G,j,m,false));check(noEx.every(x=>x!==null),"no-exclusion cap");
 const plain=anchored.map(x=>x.bound),un=noEx.map(x=>x.bound),mixed=oldMixed.map((x,j)=>max(x,max(plain[j],un[j]))),without=oldMixed.map((x,j)=>max(x,un[j]));
 const [base,old]=envelope(G,oldMixed,mom),[mb,mo]=envelope(G,plain,mom),[newBase,bound]=envelope(G,mixed,mom),[,boundNoEx]=envelope(G,without,mom);
 check(bound>=old&&bound>=boundNoEx&&bound>=mo,"matched component max");
 counts.envelopes++;if(mb>base)counts.rawAnchorGain++;if(bound>old)counts.combinedGain++;else baselineWins++;if(bound>boundNoEx)counts.exclusionGain++;if(bound>0n)counts.positive++;
 const gain=bound-old,record0={d,H,h,g:G.g,gain,old,bound,anchors:G.prefixes,clocks:anchored.map(x=>x.clocks)};
 if(best===null||gain>best.gain)best=record0;
 if(h<=H){counts.valid++;check(bound<=global[0],"independent actual-field interval");counts.globalIntervalChecks++;let gap=global[0]-bound;if(minGap===null||gap<minGap)minGap=gap;if(gain>0n)counts.validGain++;if(bestValid===null||gain>bestValid.gain)bestValid=record0;}
 }}
 return{scope:"fixed point directed integer arithmetic, s=7/8, bounded actual fields; classical theta/genus identities external; class oracle used only to add/check independent H controls",grid:denoms,counts,evals,localSweeps,strictControls,eligibilityRemovals,baselineWins,best:record(best),bestValid:record(bestValid),minActualIntervalGap:Number(minGap)/Number(P)};
}
console.log(JSON.stringify(anchorClocks410(),null,2));
