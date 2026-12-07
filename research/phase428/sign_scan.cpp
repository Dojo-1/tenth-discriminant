#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using I=int64_t;using W=__int128_t;using UW=__uint128_t;
constexpr W P=1000000000000000000LL;
constexpr W MAXW=((W(1)<<126)-1)*2+1;
string dec(W x){if(!x)return "0";bool neg=x<0;if(neg)x=-x;string s;while(x){s.push_back(char('0'+x%10));x/=10;}if(neg)s.push_back('-');reverse(s.begin(),s.end());return s;}
W cd(W x,W y){assert(x>=0&&y>0);return x/y+(x%y!=0);}
W root(W x){assert(x>=0&&x<=P*P+2*P);W z=W(sqrtl((long double)x));while(z*z>x)--z;while((z+1)*(z+1)<=x)++z;assert(z*z<=x&&x<(z+1)*(z+1));return z;}
struct Arm{W lo=0,hi=0,lastLo=0,lastHi=0,pl=0,pu=0,knum=0,kden=0,previousLo=0,previousHi=0;int first=0,ambiguous=0,last=0;};
int main(){
 constexpr I D=I(256)*256*256*256, den=512LL*314159, num=D*100000;constexpr int N=(num+den-1)/den;
 vector<int> spf(N+1),pr;vector<int8_t> lam(N+1,1),ref(N+1,1);
 for(int n=2;n<=N;n++){if(!spf[n]){spf[n]=n;pr.push_back(n);}lam[n]=-lam[n/spf[n]];for(int p:pr){if(p>spf[n]||I(p)*n>N)break;spf[p*n]=p;}}
 vector<bool> composite(N+1,false);for(int p=2;p<=N;p++)if(!composite[p]){if(I(p)*p<=N)for(I j=I(p)*p;j<=N;j+=p)composite[j]=true;for(I q=p;q<=N;){for(I j=q;j<=N;j+=q)ref[j]=-ref[j];if(q>N/p)break;q*=p;}}
 for(int n=1;n<=N;n++)assert(ref[n]==lam[n]);
 vector<Arm> arms(11);W A=0,U=0,V=0;int last=0;
 for(int n=1;n<=N;n++){
  W B=A-1;V+=2*U+B;U+=B;A+=lam[n];assert(A<=1&&U<=0&&V<0);
  W l1=P/n,u1=cd(P,n),l=root(P*P/n),u=l+1;int outstanding=0;
  for(int k=2;k<=10;k++){
   l=root(l*l1);W x=u*u1;u=root(x);if(u*u<x)++u;
   assert(l<=u&&u<=P+1);Arm &z=arms[k];if(z.first)continue;
   if(lam[n]==1){z.lo+=l;z.hi+=u;}else{z.lo-=u;z.hi-=l;}
   W b=W(1)<<k,a=b-1,dd=2*b*b*W(n)*n,K=(1-A)*dd-2*a*b*n*U-a*(a+b)*V;
   assert(K>=0&&u>0&&K<=MAXW/u);
   W lower=z.lo+K*l/dd,upper=z.hi+cd(K*u,dd);assert(lower<=upper);
   z.previousLo=z.lastLo;z.previousHi=z.lastHi;z.lastLo=lower;z.lastHi=upper;z.pl=l;z.pu=u;z.knum=K;z.kden=dd;z.last=n;
   if(upper<0)z.first=n;else{outstanding++;if(lower<0)z.ambiguous++;}
  }
  last=n;if(!outstanding)break;
 }
 cout<<"{\"scale\":\""<<dec(P)<<"\",\"cap\":"<<N<<",\"scanned_through\":"<<last<<",\"coefficient_checks\":"<<N<<",\"arms\":[";
 for(int k=2;k<=10;k++){const auto &z=arms[k];if(k>2)cout<<",";cout<<"{\"k\":"<<k<<",\"s\":\""<<((1<<k)-1)<<"/"<<(1<<k)<<"\",\"first_negative_T\":"<<z.first<<",\"last_T\":"<<z.last<<",\"previous_ambiguous\":"<<z.ambiguous<<",\"lower_scaled\":\""<<dec(z.lastLo)<<"\",\"upper_scaled\":\""<<dec(z.lastHi)<<"\",\"previous_lower_scaled\":\""<<dec(z.previousLo)<<"\",\"previous_upper_scaled\":\""<<dec(z.previousHi)<<"\",\"power_lower_scaled\":\""<<dec(z.pl)<<"\",\"power_upper_scaled\":\""<<dec(z.pu)<<"\",\"coefficient_numerator\":\""<<dec(z.knum)<<"\",\"coefficient_denominator\":\""<<dec(z.kden)<<"\"}";}
 cout<<"]}\n";
 assert(arms[3].first==321);
}
