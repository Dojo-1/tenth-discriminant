function aspect460(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");let g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1];
 const fl=(x,T=10n**12n)=>x[0]>=0n?x[0]*T/x[1]:-((-x[0]*T+x[1]-1n)/x[1]),ceil=x=>-fl(m(Q(-1),x),1n),sum=x=>x.reduce(a,Q(0)),one=Q(1),zero=Q(0),T=10n**12n;
 function log(x,N=8){if(gt(one,x)){let z=log(v(one,x),N);return [m(Q(-1),z[1]),m(Q(-1),z[0])]}let k=0n;while(gt(x,Q(2))){x=v(x,Q(2));k++}function unit(y){let z=v(s(y,one),a(y,one)),z2=m(z,z),u=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(u,Q(2*i+1)));u=m(u,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),u),m(Q(2*N+1),s(one,z2))))]}let y=unit(x),z=unit(Q(2));return[a(y[0],m(Q(k),z[0])),a(y[1],m(Q(k),z[1]))]}
 const P=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n],L=[693147n,1098612n,1609437n,1945910n,2397895n,2564949n,2833213n,2944438n,3135494n,3367295n,3433987n,3610917n,3713572n];
 for(let i=0;i<P.length;i++)if(gt(Q(L[i],1000000),log(Q(P[i]))[0]))throw Error("log floor");
 const primes=P.map((x,i)=>({p:x,l:Q(L[i],1000000),layers:sum(Array.from({length:5},(_,e)=>Q(1,x**BigInt(e+2))))}));
 const ends=new Map(),recips=new Map(),logsA=new Map();
 for(let k=25n;k<=29n;k++){
  let radial=0n;for(let i=64n;i<64n*k;i++){let u=499999n*(i-64n),w=1500001n*i+499999n*64n;radial+=T*2n*(105n*u*w**6n+35n*u**3n*w**4n+21n*u**5n*w**2n+15n*u**7n)/(105n*w**7n)}
  ends.set(k,radial);
 }
 if(ends.get(25n)!==881789125992839n)throw Error("old radial sum");
 function reciprocal(k,start){let id=k+":"+start;if(!recips.has(id)){let l1=0n,l2=0n;for(let i=start;i<64n*k;i++){l1+=T/(i+1n);l2+=64n*T/(i+1n)**2n}recips.set(id,[l1,l2])}return recips.get(id)}
 for(let z=4030n;z<=4102n;z++)logsA.set(z,Q(ceil(m(log(Q(100n*z+1n,1000000))[1],Q(1000000000))),1000000000));
 let results=[],all=[],counts={charts:0,domainRejected:0,admitted:0,positive:0,nonpositive:0};
 for(let n of [181n,185n,190n,195n,197n,198n,199n,200n]){
  let D=n**4n,R0=D/4n,ld=Q(fl(log(Q(D))[0],1000000000n),1000000000n),best=null,baseline=null,positive=0,admitted=0;
  for(let k=25n;k<=29n;k++){
   let K=a(Q(k),Q(4,1000000)),S0=R0/k,e=Q(1,S0),rhoFloor=Q(n,4),Rcube=s(rhoFloor,Q(1,1000));
   if(!gt(s(K,Q(k)),Q(k-1n,S0))||!gt(Q(1,10000),Q(19800,R0))||!gt(m(Rcube,Q(n*n)),Q(4000000,3))||S0<1000000n)throw Error("dimension guards");
   let small=sum(primes.filter(z=>z.p===3n||z.p===5n).map(z=>m(s(v(s(one,Q(1,1000000)),K),Q(z.p,3n*k*k)),z.l)));
   let residualRows=primes.filter(z=>z.p>=7n&&z.p<=k).map(z=>{let c=a(s(s(v(s(one,Q(1,1000000)),K),Q(z.p,3n*k*k)),Q(1,z.p)),v(s(Q(k,3),Q(1,2000000)),Q(z.p*z.p)));return {p:z.p,c,g:m(c,z.l)}}).filter(z=>gt(z.c,zero));
   let residual=sum(residualRows.map(z=>z.g));
   let raw=a(a(Q(32923,10000),m(Q(56,1250),K)),m(Q(999997,1000000),Q(13863,10000)));
   let horiz=sum(primes.map(z=>m(s(v(one,m(K,Q(z.p*z.p))),Q(2,R0)),z.l)));
   let radial=m(v(m(s(one,e),s(Q(1,64),e)),p(K,2)),Q(ends.get(k),T));
   for(let z=4030n;z<=4102n;z++){
    counts.charts++;
    const alpha=Q(z,10000),A=a(alpha,Q(1,1000000));
    if(!gt(s(A,alpha),Q(1,n**3n)))throw Error("ceil");
    let low=sum([m(Q(314159,100000),p(alpha,2)),m(Q(-2,n),A),m(Q(-2,n**3n),A),Q(-3,D)]);
    let need=a(Q(1,2),Q(1,4n*k));
    if(!gt(low,need)){counts.domainRejected++;all.push([Number(n),Number(k),Number(z),"rejected","","",""]);continue}
    let high=sum([m(Q(22,7),p(A,2)),m(Q(2,n),A),m(Q(2,n**3n),A),Q(1,D)]);
    let C=ceil(m(high,a(Q(4n*k),Q(4n*k-1n,S0))));
    if(C<=k||!gt(Q(4),high))throw Error("capacity");
    const ratio=v(m(Q(4n*k*n**3n),A),Q(D-(4n*k-1n))),start=ceil(m(Q(64),a(one,ratio)));
    if(start>=64n*k||!gt(Rcube,A)||!gt(m(Q(n**3n),alpha),Q(1000)))throw Error("activation");
    let [l1,l2]=reciprocal(k,start),common=v(m(m(s(one,e),s(one,m(Q(2),e))),s(one,m(Q(64),e))),p(K,2));
    let f1=m(common,Q(l1,T)),f2=m(m(common,v(s(Q(2),m(Q(3),e)),Q(6))),Q(l2,T)),save=sum([radial,f1,f2]);
    let col=sum(primes.map(z=>m(s(v(z.layers,Q(C)),Q(5,R0)),z.l)));
    let la=logsA.get(z);
    let slope=s(Q(999997,1000000),a(Q(3,4),Q(5,4n*k)));
    if(!gt(slope,zero)||!gt(s(m(Q(5,4),ld),a(Q(47724,10000),la)),zero))throw Error("uniform slope");
    let endpoint=m(Q(2,k),a(v(A,Rcube),Q(1,1000000)));
    let gap=sum([m(slope,ld),m(Q(-1),raw),small,residual,Q(693147,4000000),horiz,col,m(Q(-1),la),v(a(Q(47724,10000),la),Q(k)),Q(-3,1000000),m(Q(-1),endpoint),save]);
    const good=gt(gap,zero);counts.admitted++;admitted++;if(good){counts.positive++;positive++}else counts.nonpositive++;
    const row={n:Number(n),k:Number(k),radiusNumerator:Number(z),capacity:Number(C),longStart:Number(start),R0:R0.toString(),S0:S0.toString(),K:str(K),marginFloor1e12:fl(gap).toString(),countLowerFloor1e12:fl(low).toString(),countUpperCeil1e12:ceil(m(high,Q(T))).toString(),radialMass:ends.get(k).toString(),longFirstMass:l1.toString(),longSecondMass:l2.toString(),radialFloor1e12:fl(radial).toString(),longFirstFloor1e12:fl(f1).toString(),longSecondFloor1e12:fl(f2).toString(),geometryFloor1e12:fl(save).toString(),small35Floor1e12:fl(small).toString(),residualFloor1e12:fl(residual).toString(),columnFloor1e12:fl(col).toString(),horizontalFloor1e12:fl(horiz).toString(),logDFloor:str(ld),logRadiusUpper:str(la),margin:str(gap),residualPrimes:residualRows.map(x=>Number(x.p))};
    all.push([row.n,row.k,row.radiusNumerator,good?"positive":"nonpositive",row.marginFloor1e12,row.capacity,row.longStart]);
    if(best===null||gt(gap,best.gap))best={row,gap};
    if(k===25n&&(baseline===null||gt(gap,baseline.gap)))baseline={row,gap};
   }
  }
  results.push({n:Number(n),admitted,positive,best:best?.row??null,fixed25:baseline?.row??null});
 }
 if(counts.charts!==8*365)throw Error("chart count");
 return {counts,results,grid:all,scope:"Exact directed scalar envelopes on 8 threshold anchors x 365 (aspect,radius) configurations. New geometry, arithmetic and field transports not verified. Nonpositive gap rejects this certificate only."};
}
import {writeFileSync} from "node:fs";
const r=aspect460();
const grid=["n\tk\tradius_numerator_1e4\tstatus\tmargin_floor_1e12\tcapacity_multiple\tlong_start",...r.grid.map(x=>x.join("\t"))].join("\n")+"\n";
if(process.argv[2])writeFileSync(process.argv[2],grid);
console.log(JSON.stringify({counts:r.counts,results:r.results,scope:r.scope},null,2));
