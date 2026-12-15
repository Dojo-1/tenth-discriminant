import {readFileSync} from 'node:fs';
function cross446(table){
 const T=1000000000000n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
 function rootCeil(n,k){let lo=0n,hi=1n;while(hi**k<n)hi*=2n;while(hi-lo>1n){let m=(hi+lo)/2n;if(m**k>=n)hi=m;else lo=m}return hi}
 const anchors=[250n,251n,257n,1000n,1000000n];
 const offsets=[0,1,2,3,4,24,25,63,64,74,75,96,97,98,99];for(let z=0;offsets.length<73;z++){let k=(37*z+13)%100;if(!offsets.includes(k))offsets.push(k)}
 const count={domains:0,observations:0,cells:0,shortFinite:0,highDerivative:0,radialFinite:0,longFinite:0,oldOverlap:0,oldRGuardRejects:0,oldColumnDebtRejects:0,oldPiGuardRejects:0,radiusMutationRejects:0,wrongBandRejects:0,inflatedShortRejects:0,tailRows:0};
 let lowestD=null,highestD=0n,bandCoverage=new Set(),residueCoverage=new Set(),shortCoverage=new Set(),sectorCounts=[0,0,0,0,0];
 const domains=[];
 for(const a of anchors)for(const o of offsets){
   const D=a**4n+BigInt(o),R=D/4n,S=R/25n,v=81n**4n*D**3n,den=200n**4n;
   const rho=rootCeil(ceil(v,den),4n),sqrtHi=rootCeil(D,2n),sqrtLo=sqrtHi**2n===D?sqrtHi:sqrtHi-1n;
   if(den*rho**4n<v||den*(rho-1n)**4n>=v)throw Error("radius");
   count.radiusMutationRejects++;
   if(D<250n**4n||R<975000000n||S<39000000n||25n*S>R||1000000n*R>25000001n*S||6n*rho>S||rho<1000n||rho>=R||D>4n*R+3n||D>100n*S+99n||rho**4n*1000000n**4n>405001n**4n*D**3n)throw Error("domain");
   const cell=2n*rho-1n-sqrtHi;
   if(cell<=0n||314159n*cell**2n<=400000n*sqrtHi*(2n*R+S))throw Error("cell lower");
   const y=rho/sqrtLo,upperNum=22n*rho**2n+7n*sqrtLo*(2n*rho+2n*y+1n),upperDen=7n*sqrtLo;
   if(1000n*upperNum>519n*D*upperDen||upperNum>52n*S*upperDen)throw Error("padded upper");
   if(5n*1000000000n>6n*R||16895455n*100000000n>625000n*D)throw Error("new debts");
   if(R<1000000000n)count.oldRGuardRejects++;
   if(5n*200000000n>R)count.oldColumnDebtRejects++;
   if(157n*cell**2n<=200n*sqrtHi*(2n*R+S))count.oldPiGuardRejects++;
   domains.push({D,R,S,rho});residueCoverage.add(Number(D%100n));
   if(lowestD===null||D<lowestD)lowestD=D;if(D>highestD)highestD=D;
 }
 const specs=[];
 for(let family=0;family<5;family++)for(let k=0;k<73;k++)specs.push({family,k});
 count.domains=domains.length;count.observations=specs.length;
 for(const {D,R,S,rho} of domains)for(const {family,k} of specs){
   let r,selectedBand=null;
   if(family<4){
     const idx=family===0?k%11:family===1?11+k%53:family===2?64+k%11:75+Math.floor(1524*k/72);
     const i=BigInt(idx),w=S/64n;
     r=ceil(i*S,64n)+(w-1n)*BigInt((29*k)%73)/72n;selectedBand=i;
   }else{
     const edge=[0n,rho-1n,rho,rho+1n,S-1n,S,S+rho-1n,S+rho,R-1n,25n*S-1n,min(25n*S,R-1n)];
     r=edge[k%edge.length];
   }
   const i=64n*r/S;
   if(r<0n||r>=R)throw Error("row outside source");
   if(selectedBand!==null){
     if(i!==selectedBand||i*S>64n*r||64n*r>=(i+1n)*S)throw Error("block");
     if((i+1n)*S<=64n*r)throw Error("wrong-band control did not reject");
     count.wrongBandRejects++;
   }
   const choices=[0n,1n,S-1n,min(r,S-1n),min(r+1n,S-1n),BigInt((31*k+7)%73)*(S-1n)/72n,min(r/2n,S-1n)];
   const j=choices[k%choices.length];if(j<0n||j>=S)throw Error("derivative range");
   const short=11n<=i&&i<75n,radial=64n<=i&&i<1600n,oldLong=r>=rho+S,long=75n<=i&&oldLong;
   if(short&&long)throw Error("overlap");
   if(short&&oldLong)count.oldOverlap++;
   if(i>=1600n)count.tailRows++;
   if(i>=75n&&!long)throw Error("long guard");
   if(short){shortCoverage.add(Number(i));if(r<rho||6n*i*rho>64n*r)throw Error("short log guard")}
   if(radial){bandCoverage.add(Number(i));if(r<S||i*j>64n*r)throw Error("radial ratio guard")}
   if(j>r){count.highDerivative++}
   else{
     if(short){
       const w=table.get(Number(i));if(!w)throw Error("missing witness");
       const M=BigInt(w.savingFloor),L=BigInt(w.logFloor);
       const lhs=6n*r*r*S*M,rhs=12n*r*r*(S-1n-j)*L+6n*r*T*j*(j-1n)+T*j*(j-1n)*(2n*j-1n);
       if(lhs>rhs)throw Error("short certificate failed");
       count.shortFinite++;
       if(j===0n){const inflated=6n*r*r*S*(2n*L+T);if(inflated<=rhs)throw Error("inflated certificate accepted");count.inflatedShortRejects++}
     }
     if(radial){
       const lhs=(500001n*r+499999n*j)*i,rhs=(500001n*i+499999n*64n)*r;
       if(lhs>rhs||500001n*i+499999n*64n>1000000n*i)throw Error("radial factor");
       count.radialFinite++;
     }
     if(long){if(r-(S-2n)<rho)throw Error("falling-ratio activation");count.longFinite++}
   }
   count.cells++;sectorCounts[family]++;
 }
 if(count.cells!==365*365||count.oldOverlap===0||count.oldRGuardRejects===0||count.oldPiGuardRejects===0||count.inflatedShortRejects===0||count.highDerivative===0||shortCoverage.size!==64)throw Error("coverage/control failure");
 return {counts:count,sectorCounts,coverage:{radialBands:bandCoverage.size,shortBands:shortCoverage.size,domainResidues:residueCoverage.size,lowestD:lowestD.toString(),highestD:highestD.toString()},protocol:{anchors:anchors.map(String),offsets,axes:"365 exact source domains x 365 row/derivative recipes; deterministic crossed coordinates, not orthogonality or independent agents",positive:"guarded scalar transports and mask, not actual production Gram evaluation",negative:"radius decrement, adjacent band, inflated short lower, old domain/column/pi debts, unmasked old long predicate",limits:"finite control; shared witness table and generator; no statistical independence, no universal proof"}};
}
const table=JSON.parse(readFileSync(new URL('../phase443/receipt.json',import.meta.url),'utf8'));
console.log(JSON.stringify(cross446(new Map(table.rows.map(x=>[x.i,x]))),null,2));
