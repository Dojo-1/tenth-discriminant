#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using I=int64_t; using W=__int128_t;
string dec(W x){if(!x)return "0";bool neg=x<0;if(neg)x=-x;string s;while(x){s.push_back(char('0'+x%10));x/=10;}if(neg)s.push_back('-');reverse(s.begin(),s.end());return s;}
int main(){
 constexpr I D=I(256)*256*256*256, den=512LL*314159, num=D*100000;
 constexpr int N=(num+den-1)/den;
 static_assert(I(N)*den>=num && I(N-1)*den<num);
 vector<int> spf(N+1),pr; vector<int8_t> lam(N+1,1),ref(N+1,1);
 for(int n=2;n<=N;n++){
  if(!spf[n]){spf[n]=n;pr.push_back(n);}
  lam[n]=-lam[n/spf[n]];
  for(int p:pr){if(p>spf[n]||I(p)*n>N)break;spf[p*n]=p;}
 }
 // Independent Eratosthenes and prime-power toggles; no SPF recurrence.
 vector<bool> composite(N+1,false);I refPrimes=0,toggles=0;
 for(int p=2;p<=N;p++)if(!composite[p]){
  refPrimes++;if(I(p)*p<=N)for(I j=I(p)*p;j<=N;j+=p)composite[j]=true;
  for(I q=p;q<=N;){for(I j=q;j<=N;j+=q){ref[j]=-ref[j];toggles++;}if(q>N/p)break;q*=p;}
 }
 assert(refPrimes==I(pr.size()));
 I a=0,ar=0,maxA=numeric_limits<I>::min(),maxAafter1=numeric_limits<I>::min(),minA=0;
 int minAt=0,firstPositiveAfter1=0,firstAbove1=0,firstMaxViolation=0;
 I concavityViolations=0,positiveAfter1=0,endpointChecks=0,intervalChecks=0;
 W U=0,V=0; // U=F2'(n), V=2F2(n), using mean h=1.
 vector<int> checks={1,2,3,4,5,16,128,1024,10000,100000,1000000,N};
 cout<<"{\"discriminant_ceiling\":"<<D<<",\"pi_lower\":\"314159/100000\",\"N\":"<<N<<",\"checkpoints\":[";
 bool first=true;
 for(int n=0;n<=N;n++){
  if(n){assert(lam[n]==ref[n]);a+=lam[n];ar+=ref[n];assert(a==ar);maxA=max(maxA,a);if(n>=2){maxAafter1=max(maxAafter1,a);if(a>0){positiveAfter1++;if(!firstPositiveAfter1)firstPositiveAfter1=n;}}if(a<minA){minA=a;minAt=n;}}
  if(a>1){concavityViolations++;if(!firstAbove1)firstAbove1=n;}
  if(binary_search(checks.begin(),checks.end(),n)){
   W v=-W(n)*n,u=-W(n);I aa=0;
   for(int k=1;k<=n;k++){W x=n-k;v+=W(ref[k])*x*x;u+=W(ref[k])*x;aa+=ref[k];}
   assert(v==V&&u==U&&aa==a);endpointChecks++;
   if(!first)cout<<",";
   first=false;
   cout<<"{\"n\":"<<n<<",\"A\":"<<a<<",\"U\":\""<<dec(U)<<"\",\"V\":\""<<dec(V)<<"\"}";
  }
  if(n==N)break;
  W b=a-1,end=V+2*U+b;
  // Check all of [n,n+1], not just endpoints. A concave interior vertex
  // has value V-U^2/b; with b<0, positivity iff V*b<U^2.
  bool bad=(V>0||end>0)||(b<0&&U>0&&U<-b&&V*b<U*U);
  if(bad&&!firstMaxViolation)firstMaxViolation=n+1;
  intervalChecks++;
  U+=b;V=end;
 }
 // Hostile completely multiplicative f(n)=1: mean fixed to 1, not a character.
 // Its prefix exceeds 1 at n=2 and V(5)=sum_{k=1}^5(5-k)^2-25=5>0.
 I hostileA=2;W hostileV=-25;for(int k=1;k<=5;k++)hostileV+=W(5-k)*(5-k);
 assert(hostileA>1&&hostileV==5);
 cout<<"],\"prime_count\":"<<pr.size()<<",\"prime_power_toggles\":"<<toggles<<",\"coefficient_checks\":"<<N<<",\"prefix_checks\":"<<N<<",\"interval_checks\":"<<intervalChecks<<",\"direct_weighted_endpoint_checks\":"<<endpointChecks<<",\"maximum_A\":"<<maxA<<",\"maximum_A_after_1\":"<<maxAafter1<<",\"minimum_A\":"<<minA<<",\"minimum_A_first_at\":"<<minAt<<",\"A_at_N\":"<<a<<",\"positive_after_1\":"<<positiveAfter1<<",\"first_positive_after_1\":"<<firstPositiveAfter1<<",\"concavity_violations\":"<<concavityViolations<<",\"first_A_above_1\":"<<firstAbove1<<",\"first_maximum_violation_interval_end\":"<<firstMaxViolation<<",\"hostile\":{\"A_at_2\":"<<hostileA<<",\"V_at_5\":\""<<dec(hostileV)<<"\"}}\n";
 assert(!firstAbove1&&!firstMaxViolation&&maxA==1&&maxAafter1<=0);
}
