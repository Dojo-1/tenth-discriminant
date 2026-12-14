// Phase430 exact directed scalar guard
function fixedStrip(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a};
 const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<=0n)throw Error("denom");const g=gcd(a,b);return[a/g,b/g]};
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),gt=(a,b)=>a[0]*b[1]>b[0]*a[1],str=a=>a[0]+"/"+a[1],num=a=>Number(a[0])/Number(a[1]);
 const one=Q(1),zero=Q(0),scale=10n**12n;
 function expLower(x,N){let t=one,s=one;for(let j=1;j<=N;j++){t=div(mul(t,x),Q(j));s=add(s,t)}return s}
 function rootFloorRatio(n,d,k){let lo=0n,hi=1n;while(hi**BigInt(k)*d<=n)hi*=2n;while(hi-lo>1n){const m=(hi+lo)/2n;if(m**BigInt(k)*d<=n)lo=m;else hi=m}if(!(lo**BigInt(k)*d<=n&&hi**BigInt(k)*d>n))throw Error("root");return lo}
 let harmonic=0n;for(let n=1n;n<=1000n;n++)harmonic+=scale/n;
 if(!gt(expLower(Q(6909,1000),60),Q(1001))||!gt(sub(Q(harmonic,scale),Q(6909,1000)),Q(576,1000)))throw Error("gamma floor");
 const logGamma=add(add(add(add(Q(576,8000),Q(16449,1280000)),Q(12,5*3*512*2)),Q(108,100*4*4096)),Q(1,5*32768));
 let z3=zero;for(let n=1;n<=20;n++)z3=add(z3,Q(1,BigInt(n)**3n));z3=add(z3,Q(1,2*21*21));
 let z4=zero;for(let n=1;n<=10;n++)z4=add(z4,Q(1,BigInt(n)**4n));z4=add(z4,Q(1,3*11**3));
 if(!gt(z3,Q(6,5))||!gt(z4,Q(108,100))||!gt(pow(Q(314159,100000),2),Q(6*16449,10000)))throw Error("zeta integer constants");
 if(!gt(expLower(logGamma,5),Q(10894,10000)))throw Error("Gamma floor");
 let zl=0n;const N=256;for(let n=1n;n<=BigInt(N);n++)zl+=rootFloorRatio(scale**4n,n**7n,4);
 zl+=rootFloorRatio((4n*scale)**4n,3n**4n*BigInt(N+1)**3n,4);
 if(!gt(Q(zl,scale),Q(1962,1000)))throw Error("zeta 7/4");
 if(!gt(pow(Q(7,22),7),pow(Q(3671,10000),8)))throw Error("pi factor");
 const A=Q(3923,5000);if(!gt(mul(mul(Q(10894,10000),Q(1962,1000)),Q(3671,10000)),A))throw Error("coefficient");
 const defect=Q(48*8,81*5184*35);if(!gt(Q(1,10000),defect))throw Error("short defect");
 const P=t=>mul(Q(7,32),sub(add(sub(mul(A,pow(t,7)),mul(Q(16,3),t)),Q(32,7)),Q(1,10000)));
 if(!gt(mul(Q(7),A),Q(16,3)))throw Error("monotonicity");
 function bracket(d){const t=rootFloorRatio(scale**16n*BigInt(d),4n,16);return [P(Q(t,scale)),P(Q(t+1n,scale))]}
 const rows=[];for(let H of [1,2,3,5,10,20,50,100]){let lo=576,hi=576;while(!gt(bracket(hi)[0],Q(H)))hi*=2;while(hi-lo>1){let m=Math.floor((hi+lo)/2);if(gt(bracket(m)[0],Q(H)))hi=m;else lo=m}const l=bracket(lo),u=bracket(hi);if(gt(l[1],Q(H))||!gt(u[0],Q(H)))throw Error("ambiguous crossing");rows.push({H,firstExcludedD:hi,upperD:hi-1,previousUpperMargin:str(sub(l[1],Q(H))),firstLowerMargin:str(sub(u[0],Q(H))),previousMarginDecimal:num(sub(l[1],Q(H))),firstMarginDecimal:num(sub(u[0],Q(H)))})}
 return {scope:"Conditional fixed 7/8 real zero exclusion; exact scalar arithmetic; external theta and gamma identities",harmonicLower:str(Q(harmonic,scale)),logGammaLower:str(logGamma),zeta7over4Lower:str(Q(zl,scale)),shortDefectUpper:str(defect),coefficient:str(A),rows}
}
console.log(JSON.stringify(fixedStrip(),null,2));
