// Directed band evaluation of the reconstructed primitive-norm price.
// This evaluates a proposed weight model; it does not certify source equivalence.
#define main directed_price_main
#include "directed_price.cpp"
#undef main

U fast_root(U x){U r=std::sqrt(double(x));while(W(r+1)*(r+1)<=x)++r;while(W(r)*r>x)--r;return r;}
struct NormCount {
 U D,m,limit; std::vector<int> mu,prefix;
 NormCount(U field,U P):D(field),m((D+1)/4),limit(fast_root(P/m)),mu(limit+1,1),prefix(limit+1){
  std::vector<bool> p(limit+1,true);p[0]=false;if(limit)p[1]=false;
  for(U i=2;i<=limit;i++)if(p[i]){for(U j=i;j<=limit;j+=i){mu[j]=-mu[j];if(j!=i)p[j]=false;}if(i<=limit/i)for(U j=i*i;j<=limit;j+=i*i)mu[j]=0;}
  for(U i=1;i<=limit;i++)prefix[i]=prefix[i-1]+mu[i];
 }
 U all(U B)const{U count=0;for(U y=1;y<=fast_root(4*B/D);y++){U h=fast_root(4*B-D*y*y);if(h>=y%2)count+=(h-y%2)/2+1;}return count;}
 U primitive(U B)const{if(B<m)return 0;U dmax=fast_root(B/m);assert(dmax<=limit);I count=0;for(U d=1;d<=dmax;){U q=B/(d*d),h=std::min(dmax,fast_root(B/q));assert(h>=d);int s=prefix[h]-prefix[d-1];if(s)count+=I(s)*I(all(q));d=h+1;}assert(count>=0);return U(count);}
};
W odd(const Contract&c,U t){W z=0;for(W x=t;x<c.S;x*=W(t)*t)z+=c.sf(U(x));return z;}
W debt(const Contract&c,U t){return odd(c,t)+(t>c.cap?c.bottom(t):0);}
void count_controls(){U checks=0;for(U D:{19,67,163,331}){NormCount n(D,5000);for(U B=1;B<500;B+=7){assert(n.primitive(B)==candidates(D,B).size());checks++;}for(U B:{1000,2500,5000}){assert(n.primitive(B)==candidates(D,B).size());checks++;}}std::cout<<"primitive-count direct oracle checks="<<checks<<" PASS\n";}
int main(int argc,char**argv){count_controls();U D=331,P=13000000000ULL,m=(D+1)/4,n=3594221600,steps=argc>1?std::stoull(argv[1]):2000;assert(steps>=1&&steps<=100000);Contract c(P,n,m);NormCount counts(D,P);auto start=std::chrono::steady_clock::now();U total=counts.primitive(P);std::cout<<"primitive production count="<<total<<std::endl;assert(total==682339694);cpp_int lo=0,hi=0;U prev=0,bands=0,checked=0;for(U a=m;a<=P;){U b=std::min(P,a+std::max<U>(0,a/steps));if(a<=c.cap)b=std::min(b,c.cap);if(a<D)b=std::min(b,D-1);if(a==D)b=D;U cb=counts.primitive(b);assert(cb>=prev);U k=cb-prev;prev=cb;if(k){W rlo=c.rf(b),rhi=c.rf(a),dlo=debt(c,b),dhi=debt(c,a);assert(rlo>=dhi&&rhi>=dlo);W l=rlo-dhi,h=rhi-dlo;assert(l<=h);lo+=big(l)*k*log_bound(a).lo;hi+=big(h)*k*log_bound(b).hi;checked+=k;}bands++;a=b+1;}assert(checked==total);cpp_int den=cpp_int(c.R)*c.R*c.S*Q;std::cout<<"bands="<<bands<<" split loss under reconstructed model=";print_interval(6*lo,6*hi,den);std::cout<<std::endl;
 // A conservative ramified alternative discards all retained row and flat
 // credits for the unique pure-imaginary norm D candidate.
 assert(counts.primitive(D)-counts.primitive(D-1)==1);
 W extra=debt(c,D);for(W x=W(D)*D;x<c.S;x*=W(D)*D)extra+=c.sf(U(x));cpp_int hi_ram=hi+big(extra)*log_bound(D).hi;
 std::cout<<"upper with conservative ramified gross debit=";print_interval(6*hi_ram,6*hi_ram,den);std::cout<<"\nelapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" seconds\n";
}
