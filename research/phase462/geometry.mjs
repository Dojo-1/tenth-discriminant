function geometry462(){
 const gcd=(a,b)=>{if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a},Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");let g=gcd(n,d);return[n/g,d/g]};
 const a=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),m=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),s=(x,y)=>a(x,Q(-y[0],y[1])),v=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),gt=(x,y)=>x[0]*y[1]>y[0]*x[1],str=x=>x[0]+"/"+x[1],fl=(x,T=10n**12n)=>x[0]*T/x[1],ceil=(n,d)=>(n+d-1n)/d;
 const T=10n**12n,S0=13722800n,R0=384238404n,K=Q(28000004,1000000),one=Q(1),e=Q(1,S0);
 function radialFloor(i){const u=499999n*(i-64n),w=1500001n*i+499999n*64n;return T*2n*(105n*u*w**6n+35n*u**3n*w**4n+21n*u**5n*w**2n+15n*u**7n)/(105n*w**7n)}
 function sqr(x){return m(x,x)}
 let radial=0n,old=0n,l1=0n,l2=0n;
 for(let i=64n;i<1792n;i++){radial+=radialFloor(i);if(i<1600n)old+=radialFloor(i)}
 for(let i=79n;i<1792n;i++){l1+=T/(i+1n);l2+=64n*T/(i+1n)**2n}
 if(radial!==1007750212450037n||old!==881789125992839n||l1!==3115602970631n||l2!==769316509196n)throw Error("certificate sums");
 const B=v(m(m(s(one,e),s(Q(1,64),e)),Q(radial,T)),sqr(K));
 const c=v(m(m(s(one,e),s(one,m(Q(2),e))),s(one,m(Q(64),e))),sqr(K));
 const f1=m(c,Q(l1,T)),f2=m(m(c,v(s(Q(2),m(Q(3),e)),Q(6))),Q(l2,T)),total=a(a(B,f1),f2),oldTotal=s(total,v(m(m(s(one,e),s(Q(1,64),e)),Q(radial-old,T)),sqr(K)));
 if(!gt(total,Q(2438,100000))||gt(oldTotal,Q(2438,100000)))throw Error("old/new mask control");
 function root4(n){let lo=0n,hi=1n;while(hi**4n<n)hi*=2n;while(hi-lo>1n){let x=(hi+lo)/2n;if(x**4n>=n)hi=x;else lo=x}return hi}
 const checks={domains:0,recipes:0,radialBlocks:0,longBlocks:0,oldMaskMisses:0,oldLongInactive:0,wrongBandRejected:0,distinctRecipePairs:0};
 for(let t of [198n,199n,200n,246n,4096n])for(let z=0;z<73;z++){
   const D=t**4n+BigInt((53*z+96)%100),R=D/4n,S=R/28n,rho=root4(ceil(4041n**4n*D**3n,10000n**4n));
   if(R<R0||S<S0||R<28n*S||1000000n*R>28000004n*S||64n*rho>15n*S||rho<1000n||rho>=R)throw Error("domain");
   if(10000n**4n*(rho-1n)**4n>=4041n**4n*D**3n||10000n**4n*rho**4n<4041n**4n*D**3n)throw Error("radius");
   if(ceil(77n*S,64n)<rho+S)checks.oldLongInactive++;
   let pairs=new Set();
   for(let j=0;j<365;j++){
     let i=64n+1727n*BigInt(j)/364n,h=79n+1712n*BigInt(j)/364n,k=(S/64n-1n)*BigInt((71*j)%365)/364n;
     let r=ceil(i*S,64n)+k,u=ceil(h*S,64n)+k;
     if(r>=R||u>=R||64n*r/S!==i||64n*u/S!==h||u<rho+S)throw Error("block");
     if(64n*r/S===i+1n||64n*u/S===h+1n)throw Error("adjacent mutation");
     if(i>=1600n){if(radialFloor(i)<=0n)throw Error("tail");checks.oldMaskMisses++}
     if(i*S>64n*r||h*S>64n*u)throw Error("lower");
     checks.radialBlocks++;checks.longBlocks++;checks.recipes++;checks.wrongBandRejected+=2;pairs.add(r+":"+u)
   }
   checks.distinctRecipePairs+=pairs.size;checks.domains++
 }
 if(checks.recipes!==133225||!checks.oldMaskMisses||!checks.oldLongInactive)throw Error("controls");
 return {threshold:"1536953616",S0:S0.toString(),R0:R0.toString(),radialSum:radial.toString(),oldRadialSum:old.toString(),longFirst:l1.toString(),longSecond:l2.toString(),componentFloor1e12:[B,f1,f2,total].map(x=>fl(x).toString()),oldMaskTotalFloor1e12:fl(oldTotal).toString(),certificateSlack:str(s(total,Q(2438,100000))),checks,scope:"Exact bounded dimension/radius/block and rational certificate controls. Not actual Gram evaluation, no Lean verification."};
}
console.log(JSON.stringify(geometry462(),null,2));
