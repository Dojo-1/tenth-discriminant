function count454(){
 const ceil=(x,y)=>(x+y-1n)/y;
 function isqrt(x){if(x<0n)throw Error("negative root");if(x<2n)return x;let h=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let j=(h+x/h)/2n;if(j>=h)return h;h=j}}
 function root4ceil(x){let y=isqrt(isqrt(x));return y**4n===x?y:y+1n}
 function radius(D,a,b){let n=a**4n*D**3n,d=b**4n;let r=root4ceil(ceil(n,d));if(d*r**4n<n||d*(r-1n)**4n>=n)throw Error("radius");return r}
 function count(D,r){let Y=isqrt(r*r/D),C=2n*r+1n,maxLast=0n;for(let y=1n;y<=Y;y++){let n=r*r-D*y*y,x=isqrt(n);if(x*x>n||(x+1n)**2n<=n)throw Error("slice floor");C+=4n*x+2n;maxLast=x;}return {C,Y,last:maxLast}}
 function direct(D,r){let C=0n;for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)if(x*x+D*y*y<=r*r)C++;return C}
 function floorSum(n,q){let a=n/q,b=n%q;return q*a*(a-1n)/2n+a*b}
 const P=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n],L=[693147n,1098612n,1609437n,1945910n,2397895n,2564949n,2833213n,2944438n,3135494n,3367295n,3433987n,3610917n,3713572n];
 const T=10n**12n;
 const checks={literal:0,domains:0,exactSlices:0,oldSlices:0,oldRadiusActualPass:0,oldRadiusActualFail:0,newInterpolation:0,capacity52:0,capacity53:0,concaveUpper:0,lastSliceGuard:0,mutatedSliceRejected:0,primeCapacityCells:0,aggregateCells:0,layerChecks:0,capacityMonotonicity:0};
 for(let D=1n;D<=17n;D++)for(let r=0n;r<=20n;r++){if(count(D,r).C!==direct(D,r))throw Error("literal");checks.literal++}
 let maxRatio=0n,minRatio=null,minGain=null,min52Gain=null,min53Gain=null,minOldSlack=null,minNewSlack=null,minUpperSlack=null,rows=[];
 for(let t of [200n,201n,203n,246n,4096n])for(let k=0;k<73;k++){
  let D=t**4n+BigInt((53*k+96)%100),R=D/4n,S=R/25n,r=radius(D,811n,2000n),r0=radius(D,81n,200n),n=count(D,r),o=count(D,r0),C=n.C,Y=n.Y;
  checks.domains++;checks.exactSlices+=Number(Y+1n);checks.oldSlices+=Number(o.Y+1n);
  let required=2n*(R-1n)+(S-1n);
  if(C<=required)throw Error("actual interpolation");checks.newInterpolation++;
  if(o.C>required)checks.oldRadiusActualPass++;else checks.oldRadiusActualFail++;
  if(C>52n*S||C>53n*S)throw Error("capacity");checks.capacity52++;checks.capacity53++;
  let b=isqrt(D),h=b*b===D?b:b+1n;
  let m=isqrt(2n*r*h);if(m*m<2n*r*h)m++;
  if(n.last>m)throw Error("last slice");checks.lastSliceGuard++;
  const un=22n*r*r+7n*b*(2n*m+2n*Y+1n),ud=7n*b;
  if(C*ud>un||un>52n*S*ud)throw Error("concave envelope");checks.concaveUpper++;
  let wrong=n.last+1n;if(Y>0n&&wrong*wrong+D*Y*Y<=r*r)throw Error("mutated slice");if(Y>0n)checks.mutatedSliceRejected++;
  const ratio=C*T/D;maxRatio=ratio>maxRatio?ratio:maxRatio;minRatio=minRatio===null||ratio<minRatio?ratio:minRatio;
  let os=o.C-required,ns=C-required,us=52n*S*ud-un;
  minOldSlack=minOldSlack===null||os<minOldSlack?os:minOldSlack;minNewSlack=minNewSlack===null||ns<minNewSlack?ns:minNewSlack;minUpperSlack=minUpperSlack===null||us/ud<minUpperSlack?us/ud:minUpperSlack;
  let W=R*R*S,N=R*S,actualSum=0n,cap52Sum=0n,cap53Sum=0n;
  for(let pi=0;pi<P.length;pi++){
    let p=P[pi],last=null;
    for(let j=0;j<28;j++){
     let cap=C+(53n*S-C)*BigInt(j)/27n,weight=0n;
     for(let e=2n;e<=6n;e++){let q=cap*p**e,v=floorSum(N,q);weight+=v;checks.layerChecks++}
     if(last!==null&&weight>last)throw Error("capacity monotonicity");
     if(last!==null)checks.capacityMonotonicity++;
     last=weight;checks.primeCapacityCells++;
     if(j===0)actualSum+=2n*weight*L[pi]*T/(W*1000000n);
     if(j===27)cap53Sum+=2n*weight*L[pi]*T/(W*1000000n);
    }
    let w=0n;for(let e=2n;e<=6n;e++)w+=floorSum(N,52n*S*p**e);cap52Sum+=2n*w*L[pi]*T/(W*1000000n);
  }
  if(actualSum<13860000000n||cap52Sum<13860000000n||cap53Sum<13600000000n)throw Error("arithmetic gain");
  checks.aggregateCells++;
  minGain=minGain===null||actualSum<minGain?actualSum:minGain;min52Gain=min52Gain===null||cap52Sum<min52Gain?cap52Sum:min52Gain;min53Gain=min53Gain===null||cap53Sum<min53Gain?cap53Sum:min53Gain;
  if(k===0)rows.push({D:D.toString(),R:R.toString(),S:S.toString(),radius:r.toString(),oldRadius:r0.toString(),C:C.toString(),oldC:o.C.toString(),Y:Y.toString(),actualGainFloor1e12:actualSum.toString()})
 }
 if(checks.primeCapacityCells+checks.aggregateCells!==365*365)throw Error("grid");
 const A=405501n,a=1000000n,t=200n;
 const den=7n*a*a*1000n*t**4n*14n;
 const num=22n*A*A*(den/(7n*a*a))+1802n*(den/(1000n*t*14n))+2n*A*(den/(a*t**3n))+den/t**4n;
 if(901n**2n*1000000n<=2n*A*1000n**2n||num*1000n>=518n*den)throw Error("analytic upper");
 if(518n*(100n*16000000n+99n)>52000n*16000000n)throw Error("uniform capacity");
 return {checks,crossCells:checks.primeCapacityCells+checks.aggregateCells,minCountRatioFloor1e12:minRatio.toString(),maxCountRatioFloor1e12:maxRatio.toString(),minOldInterpolationSlack:minOldSlack.toString(),minNewInterpolationSlack:minNewSlack.toString(),minConcaveCapacitySlack:minUpperSlack.toString(),minActualColumnFloor1e12:minGain.toString(),min52ColumnFloor1e12:min52Gain.toString(),min53ColumnFloor1e12:min53Gain.toString(),analyticUpperFloor1e12:(num*T/den).toString(),anchors:rows,scope:"Exact lattice slice counts and arithmetic floor sums for 365 domains; concavity bound is an analytic candidate until formal transport, not production Gram evaluation."};
}
console.log(JSON.stringify(count454(),null,2));
