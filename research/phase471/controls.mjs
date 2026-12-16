function controls(){
 let counts={cells:0,negative:0,positive:0,zero:0,normalizedChecks:0,wrongDirectionRejected:0},examples={};
 for(let R=1n;R<=365n;R++)for(let p=1n;p<=365n;p++){
 let q=R/p,e=R%p;
 let base=2n*e**3n+6n*p*p*R*(q-1n)+3n*R*R*(p-1n)+3n*p*R*(2n*q-1n)+2n*p**3n*q+R;
 let slope=6n*p*p*R+6n*p*R+6n*p*e*(p-e),I=base-q*slope;
 let k=I<0n?"negative":I>0n?"positive":"zero";counts.cells++;counts[k]++;
 if(!examples[k])examples[k]={R:String(R),p:String(p),interceptNumerator:String(I)};
 let S=q>0n?q:1n,T=S+1n;
 // Independently evaluate original clipped valuation and proxy at two depths.
 function delta(s){let m=s-1n<q?s-1n:q;let V=R*s*m-R*m*(m+1n)/2n-p*s*m*(m+1n)/2n+p*m*(m+1n)*(2n*m+1n)/6n;return 12n*p*p*V-(2n*s-1n)*(3n*p*R*(R-1n)-6n*p*p*R)+R*(R-1n)*(2n*R-1n)}
 let diff=delta(T)*S-delta(S)*T;
 if(diff!==-I)throw Error("normalized difference");
 counts.normalizedChecks++;if(diff<0n)counts.wrongDirectionRejected++;
 }
 return {counts,examples,scope:"Exact scaled integer controls; sign classification of normalized saturation, not a field cutoff."}
}
console.log(JSON.stringify(controls(),null,2));
