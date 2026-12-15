function exactRampControls(){
 let cells=0,full=0,truncated=0,unguardedFails=0,literal=0;
 for(const S of [1,2,7,13,31])for(let R=0;R<73;R++)for(let p=1;p<=365;p++){
   let row=0;for(let r=0;r<R;r++){let k=Math.min(Math.floor(r/p),S-1);row+=k*(k+1)/2+(S-1-k)*k}
   let m=R===0?0:Math.min(S-1,Math.floor((R-1)/p));
   let layer=6*R*S*m-3*R*m*(m+1)-3*p*S*m*(m+1)+p*m*(m+1)*(2*m+1);
   if(6*row!==layer)throw Error("truncated layer formula");
   const rhs=3*R*S*(S-1)-p*S*(S-1)*(S+1);
   if(p*S<=R){if(6*row!==rhs)throw Error("full formula");full++}else{truncated++;if(6*row!==rhs)unguardedFails++}
   if(R<=12&&p<=13){let z=0;for(let r=0;r<R;r++)for(let t=0;t<S;t++)z+=Math.min(Math.floor(r/p),t);if(z!==row)throw Error("literal");literal++}
   cells++;
 }
 if(cells!==133225||!unguardedFails||!full)throw Error("control coverage");
 return {cells,full,truncated,unguardedFails,literal,scope:"Exact safe-integer bounded row sums versus truncated layer identity. Full formula checked only on p*S<=R, literal subset. No production Gram."}
}
console.log(JSON.stringify(exactRampControls(),null,2));
