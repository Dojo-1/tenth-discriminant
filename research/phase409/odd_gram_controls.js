"use strict";
function oddGram409(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 const zero=[0n,0n],one=[1n,0n],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(a,c)=>[a[0]*c,a[1]*c],mul=(a,b,D)=>[a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]];
 function pow(a,n,D){let b=one;while(n){if(n%2)b=mul(a,b,D);a=mul(a,a,D);n=Math.floor(n/2)}return b}
 const fac=[1n];for(let j=1;j<=64;j++)fac.push(fac[j-1]*BigInt(j));const choose=(n,k)=>fac[n]/(fac[k]*fac[n-k]);
 function raw(r,s,j,z,D){return j>r?zero:scale(mul(pow(z,r-j,D),pow(conj(z),s,D),D),fac[r]/fac[r-j])}
 function terms(r,s,S,p){const k=Math.min(Math.floor(r/p),S-1-s),l=Math.floor(s/(p*p)),out=[];for(let t=0;t<=k;t++)for(let u=0;u<=l;u++)out.push([r-p*t,s+t-(p*p-1)*u,(-1n)**BigInt(t+u)*choose(k,t)*choose(l,u)]);return {k,l,out}}
 function weight(j,p){let w=0;for(let e=2;e<=6;e++)w+=Math.floor(j/p**e);return w}
 function gram(E,b){return E.map(row=>E.map(col=>row.reduce((s,x,k)=>s+x*col[k]*b[k],0n)))}
 function det(M){let A=M.map(r=>r.slice()),den=1n,sign=1n,n=A.length;for(let k=0;k<n-1;k++){if(A[k][k]===0n){let t=k+1;while(t<n&&A[t][k]===0n)t++;if(t===n)return 0n;[A[k],A[t]]=[A[t],A[k]];sign=-sign}let p=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let v=A[i][j]*p-A[i][k]*A[k][j];check(v%den===0n,"Bareiss");A[i][j]=v/den}for(let i=k+1;i<n;i++)A[i][k]=0n;den=p}return sign*A[n-1][n-1]}
 function vp(n,p){let v=0;check(n!==0n,"valuation zero");while(n%p===0n){n/=p;v++}return v}
 function floorSum(n,B){const q=Math.floor(n/B),r=n%B;return B*q*(q-1)/2+q*r}
 function run(D,p,R,S,J,Q,full){
  let P=BigInt(p),rows=[];for(let r=0;r<R;r++)for(let s=0;s<S;s++)rows.push([r,s]);let all=[],keep=[];for(let j=0;j<J;j++)for(const z of Q){all.push([j,z,0],[j,z,1]);if(z[1]===0n)keep.push([j,z,0]);if(z[1]>0n)keep.push([j,z,0],[j,z,1])}
  check(keep.length===Q.length*J,"fold count");
  let rawRow=(r,s,slots)=>slots.map(([j,z,c])=>raw(r,s,j,z,D)[c]);
  let E=rows.map(([r,s])=>rawRow(r,s,all)),F=rows.map(([r,s])=>rawRow(r,s,keep));
  let b=all.map(([j,z,c])=>c?2n*D:2n),bf=keep.map(([j,z,c])=>z[1]===0n?2n:c?4n*D:4n);
  let G=gram(E,b),GF=gram(F,bf);check(G.every((row,i)=>row.every((v,k)=>v===GF[i][k])),"same original fold");
  let U=rows.map(([r,s],i)=>{let {k,l,out}=terms(r,s,S,p);check(out.every(([a,b,c])=>a>=0&&a<R&&b>=0&&b<S),"row support");let coeff=new Map();for(let [a,b,c] of out){let index=a*S+b;coeff.set(index,(coeff.get(index)||0n)+c)}check(coeff.get(i)===1n&&[...coeff].every(([j,v])=>v===0n||j<=i),"unit triangular");return {k,l,coeff}});
  const transform=(E)=>U.map(({coeff})=>E[0].map((_,j)=>[...coeff].reduce((s,[k,c])=>s+c*E[k][j],0n)));
  let UF=transform(F),UG=transform(G);
  let UGU=UG.map(row=>U.map(({coeff})=>[...coeff].reduce((s,[k,c])=>s+c*row[k],0n)));
  let aw=U.map(x=>x.k+x.l),ws=keep.map(([j])=>weight(j,p));
  let A=UF.map((row,i)=>row.map((v,k)=>{let d=P**BigInt(aw[i]+ws[k]);check(v%d===0n,"combined actual row and column quotient");return v/d}));
  let H=gram(A,bf.map((b,k)=>b*P**BigInt(2*ws[k])));
  check(UGU.every((row,i)=>row.every((v,k)=>v===P**BigInt(aw[i]+aw[k])*H[i][k])),"original matrix congruence");
  let n=rows.length,I=0;for(let e=2;e<=6;e++)I+=floorSum(n,Q.length*p**e);
  let sorted=ws.slice().sort((x,y)=>x-y).slice(0,n).reduce((a,b)=>a+b,0);check(I===sorted,"exact minimum");
  let rowMass=aw.reduce((s,x)=>s+x,0),horizontal=U.reduce((s,x)=>s+x.l,0),result={D:String(D),p,R,S,J,points:Q.length,rows:n,horizontal,rowMass,I,entries:n*n,localLower:2*(rowMass+I)};
  if(full){let dg=det(G),dh=det(H);check(dg>0n,"positive Gram");check(dg===P**BigInt(2*rowMass)*dh,"unimodular determinant identity");let valuation=vp(dg,P);check(valuation>=result.localLower,"joint determinant valuation");Object.assign(result,{valuation,detDigits:String(dg).length})}
  return result
 }
 const Q2=[[0n,1n],[0n,-1n]],Q10=Array.from({length:8},(_,j)=>[BigInt(j-4),0n]).concat([[0n,1n],[0n,-1n]]);
 const runs=[run(7n,3,10,2,10,Q2,true),run(3n,5,26,2,26,Q2,true),run(7n,3,10,10,10,Q10,false)];
 check(runs.every(x=>x.I>0),"nontrivial column");
 check(runs[2].horizontal>0,"nontrivial horizontal");
 // In a split residue ring the ordinary-jet formula cannot infer the row factor:
 // at p=3,D=2,z=sqrt(-2), z^3-zbar=-z, whose imaginary coordinate is not divisible by 3.
 let z=[0n,1n],v=add(pow(z,3,2n),scale(conj(z),-1n));
 check(v[1]%3n!==0n,"noninert negative");
 return{scope:"exact integer source and Gram controls; finite, not proof compilation",runs,negativeSplitPrime: v.map(String)}
}
console.log(JSON.stringify(oddGram409(),null,2));
