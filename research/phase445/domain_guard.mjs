function domain445(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("denom");const g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>{if(y[0]<=0n)throw Error("division");return Q(x[0]*y[1],x[1]*y[0])},p=(x,k)=>Q(x[0]**BigInt(k),x[1]**BigInt(k)),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1],fl=(x,T=1000000000n)=>x[0]*T/x[1];
 const t=250n,D=t**4n,R0=975000000n,S0=39000000n,A=Q(405001,1000000),K=Q(25000001,1000000),P=[2,3,5,7,11,13,17,19,23,29,31,37,41],L=[693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572];
 const rows=P.map((p0,i)=>{const pp=BigInt(p0),l=Q(L[i],1000000);let layers=Q(0);for(let e=2;e<=6;e++)layers=a(layers,Q(1,pp**BigInt(e)));let col=m(s(v(layers,Q(52)),Q(6,1000000000)),l),ten=m(s(v(Q(1),m(K,Q(pp**2n))),Q(2,R0)),l);return {p:p0,logFloor:L[i],columnFloor1e9:Number(fl(col)),tenFloor1e9:p0>=7?Number(fl(ten)):0}});
 const columns=rows.reduce((s,x)=>s+x.columnFloor1e9,0),ten=rows.reduce((s,x)=>s+x.tenFloor1e9,0);
 const one=Q(1);
 function logUnit(x,N){let z=v(s(x,one),a(x,one)),z2=m(z,z),u=z,y=Q(0);if(gt(one,x)||gt(x,Q(2)))throw Error("range");for(let j=0;j<N;j++){y=a(y,v(u,Q(2*j+1)));u=m(u,z2)}let lo=m(Q(2),y);return [lo,a(lo,v(m(Q(2),u),m(Q(2*N+1),s(one,z2))))]}
 const ld=logUnit(Q(D,2n**31n),8),l2=logUnit(Q(2),8),lo=a(ld[0],m(Q(31),l2[0])),hi=a(ld[1],m(Q(31),l2[1]));
 const checks=[
 ["lower log certificate",lo,Q(220858,10000)],["upper log certificate",Q(220859,10000),hi],
 ["cell debt",Q(2001,1000000),Q(1n+t*t,2n*t**3n)],
 ["cell area",m(Q(314159,100000),p(Q(402999,1000000),2)),Q(51,100)],
 ["old pi lower insufficient",Q(51,100),m(Q(157,50),p(Q(402999,1000000),2))],
 ["upper count",Q(519,1000),a(a(a(m(Q(22,7),p(A,2)),v(m(Q(2),A),Q(t))),v(m(Q(2),A),Q(t**3n))),Q(1,D))],
 ["rho/R ratio",Q(649,100000),v(A,Q(62499,1000))],
 ["endpoint debt",Q(52,100000),m(Q(2,25),Q(6491,1000000))],
 ["log over R",Q(1,1000000),Q(2000,62499n*t*t)],
 ["column debt",Q(6,1000000000),Q(5,R0)],
 ["column floor",Q(columns,1000000000),Q(1386,100000)],
 ["ten floor",Q(ten,1000000000),Q(111,25000)]];
 for(const [name,x,y] of checks)if(!gt(x,y))throw Error(name);
 const gap=[m(Q(199997,1000000),Q(220858,10000)),Q(693147,4000000),Q(-57103,10000),Q(4659,625000),Q(-1,100000000),Q(6931,1000000),Q(-2,R0),Q(111,25000),Q(1386,100000),Q(105807,100000),Q(29591,1000000)].reduce(a,Q(0));
 if(!gt(gap,Q(0)))throw Error("scalar overlap");
 return {D:D.toString(),R0:R0.toString(),S0:S0.toString(),checks:checks.map(([name,x,y])=>({name,margin:str(s(x,y))})),rows,columns,ten,coarseMargin:str(gap),coarseMarginFloor1e12:fl(gap,10n**12n).toString()};
}
console.log(JSON.stringify(domain445(),null,2));
