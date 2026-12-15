function chart453(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");let g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1],fl=(x,T=10n**12n)=>x[0]>=0n?x[0]*T/x[1]:-((-x[0]*T+x[1]-1n)/x[1]);
 const one=Q(1),zero=Q(0),T=10n**12n,K=Q(25000002,1000000),t=200n,D=t**4n,S0=16000000n,R0=400000000n,e=Q(1,S0),q=64n,A=Q(405501,1000000),a0=Q(811,2000);
 function log(x,N=24){if(gt(one,x)){let z=log(v(one,x),N);return [m(Q(-1),z[1]),m(Q(-1),z[0])]}let k=0n;while(gt(x,Q(2))){x=v(x,Q(2));k++}function unit(y){let z=v(s(y,one),a(y,one)),z2=m(z,z),u=z,L=zero;for(let i=0;i<N;i++){L=a(L,v(u,Q(2*i+1)));u=m(u,z2)}L=m(Q(2),L);return [L,a(L,v(m(Q(2),u),m(Q(2*N+1),s(one,z2))))]}let y=unit(x),z=unit(Q(2));return[a(y[0],m(Q(k),z[0])),a(y[1],m(Q(k),z[1]))]}
 let l1=0n,l2=0n,radial=0n;for(let i=77n;i<1600n;i++){l1+=T/(i+1n);l2+=64n*T/(i+1n)**2n}
 for(let i=64n;i<1600n;i++){let u=499999n*(i-64n),w=1500001n*i+499999n*64n;radial+=T*2n*(105n*u*w**6n+35n*u**3n*w**4n+21n*u**5n*w**2n+15n*u**7n)/(105n*w**7n)}
 if(radial!==881789125992839n)throw Error("radial certificate");
 const eta=m(s(one,e),s(one,m(Q(2),e))),count=s(one,m(Q(q),e));
 const B=m(v(m(s(Q(1,q),e),s(one,e)),p(K,2)),Q(radial,T));
 const F1=m(v(m(eta,count),p(K,2)),Q(l1,T));
 const F2=m(v(m(m(eta,s(Q(2),m(Q(3),e))),count),m(Q(6),p(K,2))),Q(l2,T));
 const gain=a(a(B,F1),F2);
 let column=0n,ten=0n;const P=[2,3,5,7,11,13,17,19,23,29,31,37,41],L=[693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572];
 let primeRows=P.map((x,i)=>{let layers=zero;for(let k=2;k<=6;k++)layers=a(layers,Q(1,BigInt(x)**BigInt(k)));let ll=Q(L[i],1000000);if(gt(ll,log(Q(x))[0]))throw Error("prime log");let c=fl(m(s(v(layers,Q(53)),Q(13,1000000000)),ll),1000000000n),h=x>=7?fl(m(s(v(one,m(K,Q(x*x))),Q(2,R0)),ll),1000000000n):0n;column+=c;ten+=h;return {p:x,columnFloor1e9:c.toString(),tenFloor1e9:h.toString()}});
 const upperC=Q(10567,10000),geomC=Q(273,10000),colC=Q(136,10000),tenC=Q(444,100000);
 const rawLoss=a(a(Q(32923,10000),m(Q(56,1250),Q(250001,10000))),m(Q(999997,1000000),Q(13863,10000)));
 const recovered=[3,5].map(x=>m(s(v(s(one,Q(1,1000000)),K),Q(x,1875)),Q(x===3?1098612:1609437,1000000))).reduce(a,zero);
 const residual=[7,11,13,17,19,23].map(x=>m(a(s(s(v(s(one,Q(1,1000000)),K),Q(x,1875)),Q(1,x)),v(s(Q(25,3),Q(1,2000000)),Q(x*x))),Q(L[P.indexOf(x)],1000000))).reduce(a,zero);
 const checks=[
 ["radius ceil",s(A,a0),Q(1,t**3n)],["cell debt",Q(2501,1000000),Q(1n+t*t,2n*t**3n)],
 ["cell gap",m(Q(314159,100000),p(s(a0,Q(2501,1000000)),2)),Q(51,100)],
 ["old radius guard fails",Q(51,100),m(Q(314159,100000),p(s(Q(81,200),Q(2501,1000000)),2))],
 ["upper count",Q(521,1000),a(a(a(m(Q(22,7),p(A,2)),v(m(Q(2),A),Q(t))),v(m(Q(2),A),Q(t**3n))),Q(1,D))],
 ["capacity",Q(53),m(Q(521,1000),a(Q(100),Q(99,S0)))],
 ["rho/S",s(Q(13n*t,6400),A),Q(13n*99n,6400n*t**3n)],
 ["old 6rho/S fails",m(Q(6),a0),Q(t,100)],
 ["R cubic",Q(t,4),a(Q(49999,1000),Q(3,4n*t**3n))],
 ["log over R",Q(1,1000000),Q(4000,3n*49999n*t*t)],
 ["rho/R ratio",Q(812,100000),v(A,Q(49999,1000))],
 ["endpoint error",Q(66,100000),m(Q(2,25),Q(8121,1000000))],
 ["count error",Q(3,1000000),a(Q(2,1000000),Q(3,R0))],
 ["log radius",Q(-9026,10000),log(A)[1]],
 ["upper baseline",s(a(Q(9026,10000),Q(38698,250000)),Q(663,1000000)),upperC],
 ["aspect",s(K,Q(25)),Q(24,S0)],["old aspect debt fails",Q(24,S0),Q(1,1000000)],
 ["raw linear debt",Q(1,10000),Q(19800,R0)],
 ["raw loss",Q(57987,10000),rawLoss],["small35 gain",recovered,Q(10227,100000)],["retained residual",residual,Q(17014,100000)],
 ["geometry",gain,geomC],["column debt",Q(13,1000000000),Q(5,R0)],["column",Q(column,1000000000),colC],["ten",Q(ten,1000000000),tenC],
 ["D debt",Q(2,100000000),Q(16895455,625000n*D)]
 ];
 for(const [name,x,y] of checks)if(!gt(x,y))throw Error("guard "+name+" "+str(s(x,y)));
 const logFloor=Q(fl(log(Q(D),8)[0],10000n),10000n);
 const gap=[m(Q(199997,1000000),logFloor),Q(693147,4000000),Q(-552629,100000),Q(4659,625000),Q(-2,100000000),Q(6931,1000000),Q(-2,R0),tenC,colC,upperC,geomC].reduce(a,zero);
 if(!gt(gap,zero))throw Error("gap "+str(gap));
 // Exact crossed guards. 365 source domains; 365 long-block recipes.
 const ceil=(x,y)=>(x+y-1n)/y,root=(n,k)=>{let lo=0n,hi=1n;while(hi**k<n)hi*=2n;while(hi-lo>1n){let m=(hi+lo)/2n;if(m**k>=n)hi=m;else lo=m}return hi};
 let domains=0,cells=0,oldAspect=0,oldRatio=0,oldBandInactive=0,wrongBand=0;
 for(const x of [200n,201n,203n,246n,1000000n])for(let z=0;z<73;z++){
   const d=x**4n+BigInt((53*z+96)%100),R=d/4n,S=R/25n,rho=root(ceil(811n**4n*d**3n,2000n**4n),4n),u=root(d,2n),l=u**2n===d?u:u-1n;
   if(2000n**4n*(rho-1n)**4n>=811n**4n*d**3n||2000n**4n*rho**4n<811n**4n*d**3n)throw Error("rounded radius");
   if(R<R0||S<S0||R<25n*S||1000000n*R>25000002n*S||64n*rho>13n*S||rho>=R||rho<1000n||rho**4n*1000000n**4n>405501n**4n*d**3n)throw Error("cross domain");
   let side=2n*rho-1n-u;
   if(side<=0n||314159n*side**2n<=400000n*u*(2n*R+S))throw Error("cross cell");
   let upperN=22n*rho*rho+7n*l*(2n*rho+2n*(rho/l)+1n),upperD=7n*l;
   if(1000n*upperN>521n*d*upperD||upperN>53n*S*upperD)throw Error("cross count");
   oldAspect+=Number(1000000n*R>25000001n*S);
   oldRatio+=Number(6n*rho>S);
   const old=ceil(75n*S,64n);
   oldBandInactive+=Number(old<rho+S);
   domains++;
   for(let j=0;j<365;j++){
     let i=77n+BigInt(Math.floor(1522*j/364)),start=ceil(i*S,64n),width=S/64n;
     let r=start+(width-1n)*BigInt((71*j)%365)/364n;
     if(r>=R||i*S>64n*r||64n*r>=(i+1n)*S||rho+S>r)throw Error("long block");
     if((i+1n)*S<=64n*r)throw Error("wrong band accepted");
     wrongBand++;cells++;
   }
 }
 if(cells!==365*365||!oldAspect||!oldRatio||!oldBandInactive)throw Error("negative controls");
 return {threshold:D.toString(),S0:S0.toString(),R0:R0.toString(),longStart:77,shortSaving:0,radialMass:radial.toString(),longFirstMass:l1.toString(),longSecondMass:l2.toString(),components1e12:[B,F1,F2,gain].map(x=>fl(x).toString()),column:column.toString(),ten:ten.toString(),residualFloor1e12:fl(residual).toString(),logFloor:str(logFloor),margin:str(gap),marginFloor1e12:fl(gap).toString(),guards:checks.map(([name,x,y])=>({name,margin:str(s(x,y))})),primeRows,controls:{domains,cells,oldAspect,oldRatio,oldBandInactive,wrongBand,scope:"Exact integer domain/count envelope and delayed-long activation checks; not actual ellipse enumeration, Gram evaluation or proof."}};
}
console.log(JSON.stringify(chart453(),null,2));
