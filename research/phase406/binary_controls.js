"use strict";
function binaryControls(){
 const check=(a,m)=>{if(!a)throw Error(m)};
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(a,c)=>[a[0]*c,a[1]*c],mul=(a,b,D)=>[a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 function power(a,n,D){let b=[1n,0n];while(n){if(n%2)b=mul(a,b,D);a=mul(a,a,D);n=Math.floor(n/2)}return b}
 const facts=[1n];for(let j=1;j<=40;j++)facts.push(facts[j-1]*BigInt(j));
 const choose=(n,k)=>facts[n]/(facts[k]*facts[n-k]);
 function raw(r,s,j,z,D){return j>r?[0n,0n]:scale(mul(power(z,r-j,D),power(conj(z),s,D),D),facts[r]/facts[r-j])}
 function terms(r,s){const k=Math.floor(r/4),l=Math.floor(s/4),out=[];for(let t=0;t<=k;t++)for(let u=0;u<=l;u++)out.push([r-2*t,s-2*u,(-1n)**BigInt(t+u)*choose(k,t)*choose(l,u)]);return [k+l,out]}
 function norm(r,s,j,z,D){let [a,ts]=terms(r,s),v=[0n,0n];for(const [r,s,c] of ts)v=add(v,scale(raw(r,s,j,z,D),c));let den=2n**BigInt(a);check(v.every(x=>x%den===0n),"row quotient");return v.map(x=>x/den)}
 function weight(j){let w=0;for(let p=4;p<=j;p*=2)w+=Math.floor(j/p);return w}
 function v2(n){check(n!==0n,"v2 zero");let a=0;while(n%2n===0n){n/=2n;a++}return a}
 function gram(E,b){return E.map(row=>E.map(col=>row.reduce((s,x,k)=>s+x*col[k]*b[k],0n)))}
 function det(M){let A=M.map(r=>r.slice()),den=1n,sign=1n,n=A.length;for(let k=0;k<n-1;k++){if(A[k][k]===0n){let t=k+1;while(t<n&&A[t][k]===0n)t++;if(t===n)return 0n;[A[k],A[t]]=[A[t],A[k]];sign=-sign}let p=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let v=A[i][j]*p-A[i][k]*A[k][j];check(v%den===0n,"Bareiss");A[i][j]=v/den}for(let i=k+1;i<n;i++)A[i][k]=0n;den=p}return sign*A[n-1][n-1]}
 // Independently translate the compact product in the actual order.
 function pmul(A,B,D){let C=Array.from({length:A.length+B.length-1},()=>[0n,0n]);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)C[i+j]=add(C[i+j],mul(A[i],B[j],D));return C}
 function ppow(A,n,D){let B=[[1n,0n]];while(n-- >0)B=pmul(B,A,D);return B}
 function translated(r,s,z,D){let k=Math.floor(r/4),l=Math.floor(s/4),w=conj(z),F=add(power(z,4,D),scale(power(z,2,D),-1n)),Fw=add(power(w,4,D),scale(power(w,2,D),-1n));
 let P=pmul(ppow([z,[1n,0n]],r-4*k,D),ppow([F,add(scale(power(z,3,D),4n),scale(z,-2n)),add(scale(power(z,2,D),6n),[-1n,0n]),scale(z,4n),[1n,0n]],k,D),D);
 let c=mul(power(w,s-4*l,D),power(Fw,l,D),D);
 return P.map(x=>mul(x,c,D));
 }
 let quotientChecks=0,translationChecks=0,conjChecks=0,nonzero=0,sharp=0;
 for(const D of [1n,3n,7n,20n])for(const z of [[0n,0n],[1n,0n],[0n,1n],[1n,1n],[-2n,3n],[3n,4n]])for(let r=0;r<=24;r++)for(let s of [0,1,4,7]){
 let P=translated(r,s,z,D),a=2n**BigInt(terms(r,s)[0]);
 for(let j=0;j<=r+2;j++){let x=norm(r,s,j,z,D),target=scale(P[j]||[0n,0n],facts[j]);
 check(eq(scale(x,a),target),"original expanded vs translated polynomial");translationChecks++;
 let w=weight(j),den=2n**BigInt(w);check(x.every(v=>v%den===0n),"binary column quotient");quotientChecks++;
 check(eq(norm(r,s,j,conj(z),D),conj(x)),"normalized conjugation");conjChecks++;
 if(z[1]===0n)check(x[1]===0n,"real point");
 for(const v of x)if(v!==0n){nonzero++;if(v2(v)===w)sharp++}
 }}
 function fold(D,R,S,J,Q){
 let rows=[];for(let r=0;r<R;r++)for(let s=0;s<S;s++)rows.push([r,s]);let slots=[],kept=[];for(let j=0;j<J;j++)for(const z of Q){slots.push([j,z,0],[j,z,1]);if(z[1]===0n)kept.push([j,z,0]);if(z[1]>0n)kept.push([j,z,0],[j,z,1])}check(kept.length===J*Q.length,"fold capacity");
 const G=gram(rows.map(([r,s])=>slots.map(([j,z,c])=>raw(r,s,j,z,D)[c])),slots.map(([j,z,c])=>c?2n*D:2n));
 const U=rows.map(([r,s])=>terms(r,s)[1].map(([a,b,c])=>[a*S+b,c]));const UG=U.map(row=>rows.map((_,j)=>row.reduce((sum,[k,c])=>sum+c*G[k][j],0n)));const UGU=UG.map(row=>U.map(col=>col.reduce((sum,[k,c])=>sum+row[k]*c,0n)));
 const ws=kept.map(([j])=>weight(j));const A=rows.map(([r,s])=>kept.map(([j,z,c],k)=>norm(r,s,j,z,D)[c]/(2n**BigInt(ws[k]))));
 // Factor the common trace 2 exactly once from each folded weight.
 const b=kept.map(([j,z,c],k)=>(z[1]===0n?1n:c?2n*D:2n)*2n**BigInt(2*ws[k]));
 const H=gram(A,b);const a=rows.map(([r,s])=>terms(r,s)[0]);
 for(let i=0;i<rows.length;i++)for(let j=0;j<rows.length;j++)check(UGU[i][j]===2n**BigInt(1+a[i]+a[j])*H[i][j],"same original Gram");
 const dd=det(G),dh=det(H),rowWeight=a.reduce((s,x)=>s+x,0),I=ws.sort((a,b)=>a-b).slice(0,rows.length).reduce((s,x)=>s+x,0),floor=rows.length+2*rowWeight+2*I;
 check(dd===2n**BigInt(rows.length+2*rowWeight)*dh,"determinant identity");check(dd>0n,"positive Gram control");check(v2(dd)>=floor,"non-overlap binary budget");
 return {D:String(D),R,S,J,points:Q.length,rows:rows.length,I,rowWeight,detDigits:String(dd).length,valuation:v2(dd),floor};
 }
 const Q=[[0n,0n],[1n,1n],[1n,-1n],[0n,1n],[0n,-1n]];
 const grams=[fold(7n,10,5,10,Q),fold(20n,9,4,9,Q)];
 check(grams.every(x=>x.I>0),"nontrivial column floor");
 return {scope:"exact bounded source polynomial and integer Gram controls, not Lean proof",quotientChecks,translationChecks,conjChecks,nonzeroChannels:nonzero,sharpChannels:sharp,grams};
}
console.log(JSON.stringify(binaryControls(),null,2));
