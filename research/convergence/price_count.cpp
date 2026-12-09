// Independent exact candidate/factorization-count replay of rStation papers 26/28.
// Optional diagnostic computes a candidate bare price, NOT the published price
// or a directed determinant gap. The mismatch is intentionally retained.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <numeric>
#include <vector>
using U=uint64_t; using I=int64_t; using Wide=__uint128_t;
struct Elem{U n; int u,y;};
U root(U x){U r=std::sqrt((long double)x);while(Wide(r+1)*(r+1)<=x)++r;while(Wide(r)*r>x)--r;return r;}
bool prim(int u,int y){return y>0 && (u-y)%2==0 && std::gcd(std::abs((u-y)/2),y)==1;}
std::vector<Elem> candidates(U D,U B){
 std::vector<Elem> a;
 for(U y=1;y<=root(4*B/D);++y){U hi=root(4*B-D*y*y);for(U u=y%2;u<=hi;u+=2)if(prim(u,y))a.push_back({(u*u+D*y*y)/4,int(u),int(y)});}
 std::sort(a.begin(),a.end(),[](auto a,auto b){return std::array<U,3>{a.n,U(a.u),U(a.y)}<std::array<U,3>{b.n,U(b.u),U(b.y)};});return a;
}
std::pair<int,int> multiply(U D,Elem a,Elem b,int orient){
 I u=I(a.u)*b.u-I(D)*a.y*b.y*orient,y=I(a.y)*b.u+I(a.u)*b.y*orient;
 assert(u%2==0&&y%2==0);return {int(std::abs(u/2)),int(std::abs(y/2))};
}
std::vector<Elem> irreducibles(U D,U F,const std::vector<Elem>& a){
 // Every reducible primitive nonreal candidate has two primitive nonreal factors;
 // one has norm <= sqrt(F). Enumerate all (not merely prime-norm) small factors.
 U stride=root(4*F)+1, height=root(4*F/D)+1;
 std::vector<bool> marked(stride*height,false);
 for(size_t i=0;i<a.size()&&a[i].n<=F/a[i].n;++i){
  for(size_t j=i;j<a.size()&&a[j].n<=F/a[i].n;++j){
   for(int sign:{1,-1}){auto [u,y]=multiply(D,a[i],a[j],sign);if(!prim(u,y))continue;
    assert(U(u)<stride&&U(y)<height&&U(u)*u+D*U(y)*y==4*a[i].n*a[j].n);marked[U(y)*stride+u]=true;}
  }
 }
 std::vector<Elem> g;for(auto e:a)if(!marked[U(e.y)*stride+e.u])g.push_back(e);return g;
}
// Count formal multisets with nonzero real part, primitive orientations only.
// In h=1 all nonreal irreducibles other than sqrt(-D) are split-prime
// generators; this is a conditional multiplicity, not actual unique factorization.
// For d distinct nonramified generators, count 2^(d-1) relative orientations.
U multi(const std::vector<U>& a,U bound,int k,size_t start=0,bool prior=false,bool oriented=true){
 if(k==0)return 1;
 if(start>=a.size())return 0;
 if(k==1){size_t end=std::upper_bound(a.begin()+start,a.end(),bound)-a.begin();if(end<=start)return 0;return prior&&oriented?1+2*U(end-start-1):U(end-start);}
 U count=0;
 for(size_t i=start;i<a.size();++i){U n=a[i];Wide power=1;for(int j=0;j<k;++j)power*=n;if(power>bound)break;
  U factor=(oriented&&prior&&i>start)?2:1; count+=factor*multi(a,bound/n,k-1,i,true,oriented);
 }
 return count;
}
std::array<U,5> formal(U D,U P,const std::vector<Elem>&g,bool oriented=true){
 std::vector<U>a;int ram=0;for(auto e:g){if(e.u==0){assert(e.y==2&&e.n==D);++ram;}else a.push_back(e.n);}assert(ram<=1);
 std::array<U,5> out{};for(int k=2;k<=4;++k)out[k]=multi(a,P,k,0,false,oriented)+(ram?multi(a,P/D,k-1,0,false,oriented):0);return out;
}
// Diagnostic bare row price: primary Frobenius + pure-conjugate tower
// (paper 20) and optional higher holomorphic powers. No directed log claim.
struct Price {
 static constexpr U K=17;
 U S,R; long double W;
 U rem[K][K+1]{};
 Price(U P):S(6*P/(5*K)),R(K*S),W((long double)R*R*S/3){
  for(U a=0;a<K;a++)for(U j=1;j<=K;j++){U v=(K-a*j%K)%K;rem[a][j]=rem[a][j-1]+v*(K-v);}
 }
 Wide rf(U t)const{U l=(R-1)/t;Wide x=l,a=x*(x+1)/2,b=x*(x+1)*(2*x+1)/6;
  Wide num=x*R*R+Wide(t)*t*b+K*x*R-2*Wide(R)*t*a-K*Wide(t)*a;
  num+=(l/K)*rem[t%K][K]+rem[t%K][l%K];assert(num%(2*K)==0);return num/(2*K);}
 Wide sf(U t)const{U a=S/t,b=S%t;Wide u=Wide(a)*(a-1)/2,v=Wide(a)*(a-1)*(2*a-1)/6;
  Wide f=Wide(t)*u+Wide(a)*b,g=Wide(t)*t*v+Wide(t)*(t-1)/2*u+Wide(a)*(Wide(b)*a*t+Wide(b)*(b-1)/2);
  return K*(S*f-g);}
 Wide exponent(U t,bool ghost=false)const{Wide e=rf(t);for(Wide x=Wide(t)*t;x<S;x*=Wide(t)*t)e+=sf(U(x));if(ghost)for(Wide x=Wide(t)*t*t;x<R;x*=Wide(t)*t)e+=rf(U(x));return e;}
 long double value(U t)const{return 2*(long double)exponent(t)*std::log((long double)t)/W;}
};
long double weighted(const std::vector<U>&a,const Price&price,U bound,int k,U product=1,size_t start=0,bool prior=false,U mult=1){
 if(k==0)return mult*price.value(product);
 long double res=0;
 for(size_t i=start;i<a.size();i++){U n=a[i];Wide power=1;for(int j=0;j<k;j++)power*=n;if(power>bound)break;
  U fac=(prior&&i>start)?2:1;
  res+=weighted(a,price,bound/n,k-1,product*n,i,true,mult*fac);
 }
 return res;
}
void weights(U D,U P,const std::vector<Elem>&g){
 Price p(P);std::vector<U>a;bool ram=false;for(auto e:g){if(e.u==0)ram=true;else a.push_back(e.n);}
 for(int k=2;k<=4;k++)std::cout<<std::setprecision(12)<<"primary+tower diagnostic composite credit k"<<k<<"="<<(double)(weighted(a,p,P,k)+(ram?weighted(a,p,P/D,k-1,D):0))<<std::endl;
}
// Independent small oracle: enumerate ALL candidate pairs to mark without
// the sqrt cutoff, then enumerate ordered-by-index multisets for count.
void controls(){
 for(U P:{17,51,100}){Price z(P);for(U t=1;t<=z.R+1;t++){Wide r=0,v=0;for(U s=0;s<z.S;s++)for(U j=0;j<z.R-z.K*s;j++){r+=j/t;v+=s/t;}assert(r==z.rf(t)&&v==z.sf(t));}}
 auto smallprime=[](U n){if(n<2)return false;for(U d=2;d<=n/d;d++)if(n%d==0)return false;return true;};
 auto good=irreducibles(19,3000,candidates(19,3000));for(auto e:good)assert(smallprime(e.n));
 auto bad=irreducibles(331,3000,candidates(331,3000));assert(std::any_of(bad.begin(),bad.end(),[&](auto e){return !smallprime(e.n);}));
 for(U D:{19,67,163,331})for(U F:{100,500,3000}){
  auto a=candidates(D,F),g=irreducibles(D,F,a);std::vector<std::pair<int,int>> marks;
  for(auto x:a)for(auto y:a)if(x.n<=F/y.n)for(int sign:{1,-1}){auto z=multiply(D,x,y,sign);if(prim(z.first,z.second))marks.push_back(z);}
  std::sort(marks.begin(),marks.end());size_t i=0;for(auto x:a)if(!std::binary_search(marks.begin(),marks.end(),std::make_pair(x.u,x.y))){assert(i<g.size()&&g[i].u==x.u&&g[i].y==x.y);++i;}assert(i==g.size());
 }
 std::vector<U> a={2,2,3,5,7};for(U B=1;B<1000;B++)for(int k=1;k<=4;k++){
  U ans=0;auto walk=[&](auto&&self,int left,size_t start,U product,int distinct,bool prior)->void{if(!left){ans+=U(1)<<(distinct-1);return;}for(size_t i=start;i<a.size();i++)if(a[i]<=B/product)self(self,left-1,i,product*a[i],distinct+(!prior||i>start),true);};walk(walk,k,0,1,0,false);assert(ans==multi(a,B,k));
 }
}
int main(int argc,char**argv){controls();U D=argc>1?std::stoull(argv[1]):331,P=argc>2?std::stoull(argv[2]):13000000000ULL;assert(D==19||D==67||D==163||D==331);assert(P>=(D+1)/4&&P<=13000000000ULL);U m=(D+1)/4,F=P/m;auto t=std::chrono::steady_clock::now();auto a=candidates(D,F);std::cout<<"D="<<D<<" P="<<P<<" F="<<F<<" candidates="<<a.size()<<std::endl;auto g=irreducibles(D,F,a);std::cout<<"G="<<g.size()<<std::endl;auto f=formal(D,P,g);auto raw=formal(D,P,g,false);std::cout<<"unoriented k2="<<raw[2]<<" k3="<<raw[3]<<" k4="<<raw[4]<<" total="<<raw[2]+raw[3]+raw[4]<<std::endl;std::cout<<"k2="<<f[2]<<" k3="<<f[3]<<" k4="<<f[4]<<" total="<<f[2]+f[3]+f[4]<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<std::endl;
 if(D==331&&P==13000000000ULL){assert(g.size()==4998615);assert(raw[2]+raw[3]+raw[4]==196563314);}std::cout<<"PASS\n";if(argc>3)weights(D,P,g);
}
