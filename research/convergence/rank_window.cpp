// Independent rank subsystem replay, rStation papers 22 and 28.
// C++17; exact integer arithmetic, with 128-bit intermediate products.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using I = __int128_t;
using U = uint64_t;
std::string dec(I x){if(!x)return "0";bool neg=x<0;if(neg)x=-x;std::string s;while(x){s.push_back('0'+x%10);x/=10;}if(neg)s+='-';std::reverse(s.begin(),s.end());return s;}
U isqrt(U x){U l=0,h=1ULL<<32;while(h-l>1){U m=l+(h-l)/2;if(I(m)*m<=x)l=m;else h=m;}return l;}
U modpow(U a,U b,U p){U t=1;while(b){if(b&1)t=I(t)*a%p;a=I(a)*a%p;b/=2;}return t;}
std::vector<U> primes(U a,U b){std::vector<bool> prime(b+1,true);prime[0]=prime[1]=false;for(U i=2;i*i<=b;++i)if(prime[i])for(U j=i*i;j<=b;j+=i)prime[j]=false;std::vector<U> out;for(U i=std::max<U>(a+1,2);i<=b;++i)if(prime[i])out.push_back(i);return out;}
I mu(U p,U J,U e){U t=J/p,u=J%p,k=std::min(e+1,t);I x=I(k)*(p-e)+I(k)*(k-1)/2;if(e>=t && u>e-t)x+=u-(e-t);return x;}
I mu_slow(U p,U J,U e){I sum=0;for(U l=0;l<=e;++l){U L=J>l*p?std::min(p,J-l*p):0;if(L>e-l)sum+=L-(e-l);}return sum;}
struct Result{I n=0,required=0,margin=0,prev_margin=0;U inequalities=0,bind_p=0,bind_e=0,margin_p=0,margin_e=0;};
// Compute every inequality n mu_e > B_e, including strict integer rounding.
Result rank(const std::vector<U>& ps,U K,U R,U J){Result z;assert(!ps.empty());for(U p:ps){assert(K<p&&p<R&&I(R)<=I(p)*p&&1<=J&&J<=R);I B=0;U d=(R-1)/p;for(U e=0;e<=d;++e){U a=R-e*p-1;B+=I(p)*(a/K)+a%K-e;I m=mu(p,J,e);assert(m>0);I need=B/m+1;if(need>z.required){z.required=need;z.bind_p=p;z.bind_e=e;}++z.inequalities;}}z.n=((z.required+799)/800)*800;z.margin=I(1)<<120;z.prev_margin=z.margin;for(U p:ps){I B=0;for(U e=0;e<=(R-1)/p;++e){U a=R-e*p-1;B+=I(p)*(a/K)+a%K-e;I m=mu(p,J,e);I v=z.n*m-B;if(v<z.margin){z.margin=v;z.margin_p=p;z.margin_e=e;}z.prev_margin=std::min(z.prev_margin,(z.n-800)*m-B);}}assert(z.margin>0&&z.prev_margin<=0);return z;}
// Count nonnegative t and positive y with equal parity and odd norm.
// For an odd split prime p>D under h=1, signs and conjugation give
// a representation 4p=t^2+D*y^2 here. Include t=0 conservatively.
U parity_count(U D,U A,U B){U count=0;for(U y=1;y<=isqrt(4*B/D);++y){U dy=D*y*y;U lo=(dy<=4*A?isqrt(4*A-dy)+1:0), hi=isqrt(4*B-dy);if(lo%2!=y%2)++lo;for(U t=lo;t<=hi;t+=2)if(((t*t+dy)/4)%2)++count;}return count;}
void run(U D,U P,U A,U B){const U K=17,S=6*P/(5*K),R=K*S,J=16*R/125;const I M=I(R)*(S+1)/2;auto ps=primes(A,B);auto z=rank(ps,K,R,J);U inert=0,first_inert=0;for(U p:ps){assert(p>D&&p%2);if(modpow(p-D%p,(p-1)/2,p)==p-1){++inert;if(!first_inert)first_inert=p;}}U parity=parity_count(D,A,B); // conservative integer diameter using sqrt(D)<ceil_sqrt(D), pi>3
U sd=isqrt(D)+1,sd4=isqrt(D+4)+1;U radceil=isqrt(U((z.n*sd+5)/6))+1;U diam=2*radceil+(sd4+1)/2;assert(diam<A);std::cout<<"D="<<D<<" P="<<P<<" window=("<<A<<","<<B<<"] K="<<K<<" S="<<S<<" R="<<R<<" J="<<J<<" M="<<dec(M)<<" primes="<<ps.size()<<" inert="<<inert<<" first_inert="<<first_inert<<" parity_count="<<parity<<" inequalities="<<z.inequalities<<" required="<<dec(z.required)<<" n="<<dec(z.n)<<" margin="<<dec(z.margin)<<" previous_margin="<<dec(z.prev_margin)<<" bind="<<z.bind_p<<":"<<z.bind_e<<" margin_at="<<z.margin_p<<":"<<z.margin_e<<" diameter_upper="<<diam<<" surplus="<<dec(z.n*J-M)<<" / "<<dec(M)<<"\n";if(D==331&&P==13000000000ULL&&A==2400000&&B==2460000){assert(ps.size()==4069&&inert==2024&&z.inequalities==26123416&&z.n==3594221600LL&&z.margin==1248110752750LL);}if(D==307&&A==2400000&&B==2460000)assert(parity==4028);if(D==307&&A==3200000&&B==3280000)assert(parity==5349);}
int main(){for(U p:{3,5,7,11,13})for(U J=1;J<=p*p;++J)for(U e=0;e<p;++e)assert(mu(p,J,e)==mu_slow(p,J,e));for(U D:{19,163,307,331})for(U a=1;a<40;++a){U b=a+20,n=0;for(U t=0;t<=isqrt(4*b);++t)for(U y=1;y<=isqrt(4*b/D);++y)if(t%2==y%2&&4*a<t*t+D*y*y&&t*t+D*y*y<=4*b&&((t*t+D*y*y)/4)%2)++n;assert(n==parity_count(D,a,b));}run(331,13000000000ULL,800000,820000);run(331,13000000000ULL,2400000,2460000);run(307,13000000000ULL,2400000,2460000);run(307,13000000000ULL,3200000,3280000);run(307,13000000000ULL,6000010,6000011);std::cout<<"PASS: published rank receipt, strict minimality, parity and slow oracle controls\n";}
