// Directed replay of the proposed DF17 composite price, conditional on its
// mathematical identification. Exact integer coefficient and logarithm bounds.
// Not a replay of the unavailable original verifier or a full field certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using boost::multiprecision::cpp_int;
using U=uint64_t; using I=int64_t; using W=__uint128_t;
struct Elem{U n;int u,y;};
U root(U x){U r=std::sqrt((long double)x);while(W(r+1)*(r+1)<=x)++r;while(W(r)*r>x)--r;return r;}
bool prim(int u,int y){return y>0&&(u-y)%2==0&&std::gcd(std::abs((u-y)/2),y)==1;}
std::vector<Elem> candidates(U D,U B){std::vector<Elem>a;for(U y=1;y<=root(4*B/D);++y){U hi=root(4*B-D*y*y);for(U u=y%2;u<=hi;u+=2)if(prim(u,y))a.push_back({(u*u+D*y*y)/4,int(u),int(y)});}std::sort(a.begin(),a.end(),[](auto a,auto b){return std::array<U,3>{a.n,U(a.u),U(a.y)}<std::array<U,3>{b.n,U(b.u),U(b.y)};});return a;}
std::pair<int,int> multiply(U D,Elem a,Elem b,int o){I u=I(a.u)*b.u-I(D)*a.y*b.y*o,y=I(a.y)*b.u+I(a.u)*b.y*o;assert(u%2==0&&y%2==0);return {int(std::abs(u/2)),int(std::abs(y/2))};}
std::vector<Elem> irreducibles(U D,U F,const std::vector<Elem>&a){U stride=root(4*F)+1,height=root(4*F/D)+1;std::vector<bool>marked(stride*height);for(size_t i=0;i<a.size()&&a[i].n<=F/a[i].n;++i)for(size_t j=i;j<a.size()&&a[j].n<=F/a[i].n;++j)for(int o:{1,-1}){auto[u,y]=multiply(D,a[i],a[j],o);if(!prim(u,y))continue;assert(U(u)<stride&&U(y)<height&&U(u)*u+D*U(y)*y==4*a[i].n*a[j].n);marked[U(y)*stride+u]=true;}std::vector<Elem>g;for(auto e:a)if(!marked[U(e.y)*stride+e.u])g.push_back(e);return g;}
struct Contract {static constexpr U K=17; U S,R,J,n,Mdiv,extra,cap; W M; long double norm; U rem[K][K+1]{};
 Contract(U P,U nodes,U m):S(6*P/(5*K)),R(K*S),J(16*R/125),n(nodes),M(W(R)*(S+1)/2),norm((long double)R*R*S/3){Mdiv=M/n;extra=M%n;cap=std::min(J-1,m*m*m*m-1);for(U a=0;a<K;a++)for(U j=1;j<=K;j++){U v=(K-a*j%K)%K;rem[a][j]=rem[a][j-1]+v*(K-v);}}
 W rf(U t)const{U l=(R-1)/t;W x=l,a=x*(x+1)/2,b=x*(x+1)*(2*x+1)/6;W num=x*R*R+W(t)*t*b+K*x*R-2*W(R)*t*a-K*W(t)*a;num+=(l/K)*rem[t%K][K]+rem[t%K][l%K];assert(num%(2*K)==0);return num/(2*K);}
 W sf(U t)const{U a=S/t,b=S%t;W u=W(a)*(a-1)/2,v=W(a)*(a-1)*(2*a-1)/6;W f=W(t)*u+W(a)*b,g=W(t)*t*v+W(t)*(t-1)/2*u+W(a)*(W(b)*a*t+W(b)*(b-1)/2);return K*(S*f-g);}
 static W floor_sum(U n,U t){U a=n/t,b=n%t;return W(t)*a*(a-1)/2+W(a)*b;}
 W bottom(U t)const{return W(n)*floor_sum(Mdiv,t)+W(extra)*(Mdiv/t);}
};
W add_checked(W a,W b){assert(b<=~W(0)-a);return a+b;}
W mul_checked(W a,U b){assert(!b||a<=~W(0)/b);return a*b;}
W debit(const Contract&c,U t){assert(t>=2);W e=c.rf(t);for(W x=t;x<c.S;x*=W(t)*t){W a=c.sf(U(x));assert(e>=a);e-=a;}if(t>c.cap){W a=c.bottom(t);assert(e>=a);e-=a;}return e;}
// All bounds are nonnegative fixed-point multiples of 2^-56.
constexpr U Q=U(1)<<56;
U ceildiv(W a,U b){return U(a/b+(a%b!=0));}
struct Log{U lo,hi;};
Log atanh_log(U numerator,U denominator){assert(numerator<=denominator/3);U lo=W(Q)*numerator/denominator,hi=ceildiv(W(Q)*numerator,denominator);U l2=W(lo)*lo/Q,h2=ceildiv(W(hi)*hi,Q);U pl=lo,ph=hi,L=0,H=0;for(U k=0;k<24;k++){U j=2*k+1;L+=2*(pl/j);H+=2*ceildiv(ph,j);pl=W(pl)*l2/Q;ph=ceildiv(W(ph)*h2,Q);}return {L,H+3*ph};}
Log log_bound(U x){assert(x>0);U base=1,k=0;while(base<=x/2){base*=2;k++;}auto a=atanh_log(x-base,x+base),b=atanh_log(1,3);return {a.lo+k*b.lo,a.hi+k*b.hi};}
cpp_int big(W x){return (cpp_int(U(x>>64))<<64)+U(x);}
std::string scaled(cpp_int n,U digits){std::string s=n.convert_to<std::string>();if(s.size()<=digits)s=std::string(digits+1-s.size(),'0')+s;return s.substr(0,s.size()-digits)+"."+s.substr(s.size()-digits);}
void print_interval(cpp_int low,cpp_int high,const cpp_int&den,U digits=14){cpp_int scale=1;for(U j=0;j<digits;j++)scale*=10;cpp_int l=low*scale/den,u=(high*scale+den-1)/den;std::cout<<"["<<scaled(l,digits)<<", "<<scaled(u,digits)<<"]";}
struct Ledger{std::vector<W> weights; W ram=0;U count=0,orientations=0;explicit Ledger(size_t n):weights(n){};};
void walk(const std::vector<U>&a,const Contract&c,U limit,int k,Ledger&v,std::array<size_t,4>&indices,int depth=0,U prod=1,size_t start=0,bool prior=false,U mult=1,bool ram=false){
 assert(depth>=0&&k>=0&&depth+k<=4);
 if(k==0){W e=mul_checked(debit(c,prod),mult);for(int j=0;j<depth;j++)v.weights[indices[j]]=add_checked(v.weights[indices[j]],e);if(ram)v.ram=add_checked(v.ram,e);v.count++;v.orientations+=mult;return;}
 for(size_t i=start;i<a.size();i++){U n=a[i];W power=1;for(int j=0;j<k;j++)power*=n;if(power>limit)break;U fac=(prior&&i>start)?2:1;assert(depth<4);indices.at(depth)=i;walk(a,c,limit/n,k-1,v,indices,depth+1,prod*n,i,true,mult*fac,ram);}
}
std::pair<cpp_int,cpp_int> interval(const std::vector<U>&a,const Ledger&v,U D){cpp_int L=0,H=0;for(size_t i=0;i<a.size();i++)if(v.weights[i]){auto z=log_bound(a[i]);auto w=big(v.weights[i]);L+=w*z.lo;H+=w*z.hi;}auto z=log_bound(D);L+=big(v.ram)*z.lo;H+=big(v.ram)*z.hi;return {6*L,6*H};}
void controls(){U tests=0;for(U P:{17,51,100}){Contract c(P,9,83);for(U t=2;t<=c.R+1;t++){W r=0,s=0,b=0;for(U y=0;y<c.S;y++)for(U x=0;x<c.R-c.K*y;x++){r+=x/t;s+=y/t;}for(U j=0;j<c.Mdiv;j++)b+=W(c.n)*(j/t);b+=W(c.extra)*(c.Mdiv/t);assert(c.rf(t)==r&&c.sf(t)==s&&c.bottom(t)==b);tests++;}}
 // Known answer: 0.693147180559945309417232121458176568. Exact rational comparison.
 auto z=log_bound(2);cpp_int ref("693147180559945309417232121458176568"),den=1;for(int k=0;k<36;k++)den*=10;assert(cpp_int(z.lo)*den<=ref*Q && (ref+1)*Q<=cpp_int(z.hi)*den);
 U logchecks=0;for(U a=1;a<=100;a++)for(U b=1;b<=100;b++){auto x=log_bound(a),y=log_bound(b),p=log_bound(a*b);assert(p.lo<=x.hi+y.hi&&x.lo+y.lo<=p.hi);logchecks++;}
 // Small multiset oracle: all nondecreasing pairs and exact coefficient sums.
 Contract c(100000,1000,83);std::vector<U>a{83,89,101,103};Ledger v(a.size());std::array<size_t,4> idx{};walk(a,c,100000,2,v,idx);std::vector<W> expected(a.size());U count=0,ori=0;for(size_t i=0;i<a.size();i++)for(size_t j=i;j<a.size();j++)if(a[i]*a[j]<=100000){U m=i==j?1:2;auto e=debit(c,a[i]*a[j])*m;expected[i]+=e;expected[j]+=e;count++;ori+=m;}assert(v.weights==expected&&v.count==count&&v.orientations==ori);std::cout<<"literal floor controls="<<tests<<" log product controls="<<logchecks<<" coefficient oracle PASS\n";
}

struct Slope {
 W lo=0,hi=0;U count=0,orientations=0;
 void add(U n,U mult=1){auto z=log_bound(n);lo=add_checked(lo,W(z.lo)*mult/n);hi=add_checked(hi,ceildiv(W(z.hi)*mult,n));count++;orientations+=mult;}
};
void slope_walk(const std::vector<U>&a,U limit,int k,Slope&v,U prod=1,size_t start=0,bool prior=false,U mult=1){
 if(k==0){v.add(prod,mult);return;}
 for(size_t i=start;i<a.size();i++){U n=a[i];W power=1;for(int j=0;j<k;j++)power*=n;if(power>limit)break;U fac=(prior&&i>start)?2:1;slope_walk(a,limit/n,k-1,v,prod*n,i,true,mult*fac);}
}
std::pair<W,W> capped_slope(const std::vector<Elem>&a,const std::vector<U>&g,U D,U cap,bool ram){
 Slope c,b;for(auto e:a){if(e.n>cap)break;if(e.u)c.add(e.n);}
 for(int k=2;k<=3;k++){slope_walk(g,cap,k,b);if(ram)slope_walk(g,cap/D,k-1,b,D);}
 assert(c.lo>=b.hi);std::cout<<"slope candidate count="<<c.count<<" composite multiset count="<<b.count<<" oriented composite count="<<b.orientations<<" split first-power interval=";print_interval(big(c.lo-b.hi),big(c.hi-b.lo),Q);std::cout<<std::endl;
 return {c.lo-b.hi,c.hi-b.lo};
}
std::vector<U> primes(U X){std::vector<bool>p(X+1,true);p[0]=p[1]=false;for(U i=2;i<=X/i;i++)if(p[i])for(U j=i*i;j<=X;j+=i)p[j]=false;std::vector<U>v;for(U i=2;i<=X;i++)if(p[i])v.push_back(i);return v;}
U pow_mod(U a,U b,U n){U r=1;while(b){if(b%2)r=W(r)*a%n;a=W(a)*a%n;b/=2;}return r;}
void slope_control(){U D=19,cap=624;auto a=candidates(D,cap),g=irreducibles(D,cap/5,candidates(D,cap/5));std::vector<U>v;bool ram=false;for(auto e:g){if(e.u)v.push_back(e.n);else ram=true;}auto [l,h]=capped_slope(a,v,D,cap,ram);Slope oracle;for(U p:primes(cap))if(p>2&&p!=D&&pow_mod((p-D%p)%p,(p-1)/2,p)==1)oracle.add(p);assert(l<=oracle.hi&&oracle.lo<=h);std::cout<<"D=19 true-class-one direct splitting-law slope control PASS\n";}
void slope_production(const std::vector<Elem>&a,const std::vector<U>&g,U D,U cap,bool ram){
 auto [l,h]=capped_slope(a,g,D,cap,ram);U X=1000000;W baseL=0,baseH=0;auto ps=primes(X);for(U p:ps){auto z=log_bound(p);baseL+=z.lo/(p*(p-1));baseH+=ceildiv(z.hi,p*(p-1));}
 // Tail bound: sum_{n>X} log(n)/(n(n-1)) <= ((X+1)/X) integral_X^infty log(t)/t^2 dt.
 U tail=ceildiv(W(X+1)*(log_bound(X).hi+Q),X*X);std::cout<<"universal higher-power series interval=";print_interval(big(baseL),big(baseH+tail),Q);std::cout<<"; primes="<<ps.size()<<"\nproposed full slope interval=";print_interval(big(l+baseL),big(h+baseH+tail),Q);std::cout<<std::endl;
 // Check rounded public receipt 6.5942 (nearest 4 decimals) without assuming source equality.
 assert((l+baseL)*100000>=W(659415)*Q&&(h+baseH+tail)*100000<W(659425)*Q);
}

int main(){controls();slope_control();auto start=std::chrono::steady_clock::now();U D=331,P=13000000000ULL,m=(D+1)/4,F=P/m,n=3594221600;Contract c(P,n,m);std::cout<<"R="<<c.R<<" S="<<c.S<<" J="<<c.J<<" cap="<<c.cap<<" Mdiv="<<c.Mdiv<<" extra="<<c.extra<<std::endl;auto a=candidates(D,F),g=irreducibles(D,F,a);assert(a.size()==8220993&&g.size()==4998615);std::vector<U>v;bool ram=false;for(auto e:g){if(!e.u){assert(e.y==2&&e.n==D);ram=true;}else v.push_back(e.n);}assert(ram);slope_production(a,v,D,c.cap,ram);a.clear();a.shrink_to_fit();g.clear();g.shrink_to_fit();cpp_int den=cpp_int(c.R)*c.R*c.S*Q,lo=0,hi=0;std::array<size_t,4>idx{};const U counts[]={0,0,177862574,18303141,397599};for(int k=2;k<=4;k++){Ledger ledger(v.size());walk(v,c,P,k,ledger,idx);walk(v,c,P/D,k-1,ledger,idx,0,D,0,false,1,true);assert(ledger.count==counts[k]);auto [l,h]=interval(v,ledger,D);lo+=l;hi+=h;std::cout<<"k="<<k<<" count="<<ledger.count<<" orientations="<<ledger.orientations<<" interval=";print_interval(l,h,den);std::cout<<std::endl;}std::cout<<"total=";print_interval(lo,hi,den);std::cout<<std::endl;assert(lo*1000000000000LL>=cpp_int("4288062500878")*den&&hi*1000000000000LL<=cpp_int("4288062501055")*den);std::cout<<"PASS: total is inside published paper 28 independent arithmetic audit interval; elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" seconds\n";return 0;}
