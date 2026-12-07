#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using namespace std;
using I=int64_t; using W=__int128_t;
int jacobi(int64_t a,int n){assert(n>0 && n%2);a=(a%n+n)%n;int s=1;while(a){while(a%2==0){a/=2;if(n%8==3||n%8==5)s=-s;}
int old=n;n=(int)a;a=old;if(a%4==3&&n%4==3)s=-s;a%=n;}return n==1?s:0;}
int kronecker(int d,int n){int s=1;while(n%2==0){n/=2;if(d%2==0)return 0;if(d%8==3||d%8==5)s=-s;}return s*jacobi(-I(d),n);}
int main(int argc,char**argv){int L=argc>1?atoi(argv[1]):50000;assert(L>=5&&L<=100000);vector<int> spf(L+1),pr;vector<bool> sqfree(L+1,true);for(int n=2;n<=L;n++){if(!spf[n]){spf[n]=n;pr.push_back(n);}for(int p:pr){if(p>spf[n]||I(p)*n>L)break;spf[p*n]=p;}int p=spf[n];sqfree[n]=(n/p)%p!=0 && sqfree[n/p];}
vector<int8_t> chi(L+1);I fields=0,intervals=0,bernfail=0,exactfail=0,derivfail=0,endpoint_checks=0,char_checks=0,min_h=INT64_MAX;int first_bern=0,first_exact=0,first_deriv=0;I max_mu=0;I minfail=0, first_min=0, min_n=0,min_U=0,min_V=0,min_b=0,min_H4=0; vector<I> strata(10);int witness_d=0,witness_n=0;I witness_U=0,witness_V=0,witness_b=0;
for(int d=5;d<=L;d++){
 if(!((d%4==3&&sqfree[d])||(d%4==0&&(d/4%4==1||d/4%4==2)&&sqfree[d/4])))continue;
 fields++; strata[min(9,(d-1)/5000)]++; chi[1]=1;I mu=0;int M=(d-1)/2;
 for(int n=2;n<=M;n++){int p=spf[n];chi[n]=(p==n)?kronecker(d,n):chi[p]*chi[n/p];}
 for(int n=1;n<=M;n++)mu+=I(d-2*n)*chi[n];assert(mu%d==0&&mu>0);I h=mu/d;max_mu=max(max_mu,h);min_h=min(min_h,h);
 // Integer scaled primitive: U=d*P1, V=2d*F2; interval polynomial V+2U*x+b*x^2.
 // h is integer for d>4; cancel d here, so U=P1 and V=2F2 have integral coefficients.
 I H4=-h*I(d)*d;for(int n=1;n<=M;n++)H4+=I(d-2*n)*(d-2*n)*chi[n];
 I A=0,U=0,V=0;bool bf=false,ef=false,df=false,mf=false;
 for(int n=0;n<d;n++){
  if(n>0){int c=(n<=M)?chi[n]:(2*n==d?0:-chi[d-n]);A+=c; if(d<=500||d%997==0){assert(c==kronecker(d,n));char_checks++;}}
  I b=A-h;I end=V+2*U+b; intervals++;
  if(max({V,V+U,end})>0){bf=true;if(!first_bern)first_bern=d;}
  bool bad=(V>0||end>0); if(b<0 && U>0 && U<-b && W(V)*b<W(U)*U)bad=true;
  bool low=4*V<H4||4*end<H4; if(b>0&&U<0&&-U<b&&W(4*V-H4)*b<4*W(U)*U)low=true;
  if(low){mf=true;if(!first_min){first_min=d;min_n=n;min_U=U;min_V=V;min_b=b;min_H4=H4;}}
  if(bad){ef=true;if(!first_exact){first_exact=d;witness_d=d;witness_n=n;witness_U=U;witness_V=V;witness_b=b;}}
  if(n+1<=d/2&&max(U,U+b)>0){df=true;if(!first_deriv)first_deriv=d;}
  // Independently check direct weighted character formula, at a small fixed subset of endpoints.
  if((d<=500||d%997==0) && (n==0||n==d/4||n==d/2||n==d-1)){
    I t=n+1; W q=-W(h)*t*t;for(int k=1;k<t;k++){int c=kronecker(d,k);q+=W(c)*(t-k)*(t-k);}assert(q==end);endpoint_checks++;
  }
  U+=b;V=end;
 }
 assert(A==0&&U==0&&V==0);bernfail+=bf;exactfail+=ef;derivfail+=df;minfail+=mf;
}
cout<<"{\"limit\":"<<L<<",\"fields\":"<<fields<<",\"unit_intervals\":"<<intervals<<",\"bernstein_fail_fields\":"<<bernfail<<",\"exact_max_fail_fields\":"<<exactfail<<",\"first_bernstein_fail\":"<<first_bern<<",\"first_exact_fail\":"<<first_exact<<",\"first_half_derivative_fail_fields\":"<<derivfail<<",\"first_derivative_fail\":"<<first_deriv<<",\"direct_endpoint_checks\":"<<endpoint_checks<<",\"direct_character_checks\":"<<char_checks<<",\"min_h\":"<<min_h<<",\"max_h\":"<<max_mu<<",\"witness\":{\"d\":"<<witness_d<<",\"n\":"<<witness_n<<",\"U\":"<<witness_U<<",\"V\":"<<witness_V<<",\"b\":"<<witness_b<<"},\"strata\":[";for(int i=0;i<10;i++){if(i)cout<<",";cout<<strata[i];}cout<<"],\"half_minimum_fail_fields\":"<<minfail<<",\"first_half_minimum_fail\":"<<first_min<<",\"minimum_witness\":{\"d\":"<<first_min<<",\"n\":"<<min_n<<",\"U\":"<<min_U<<",\"V\":"<<min_V<<",\"b\":"<<min_b<<",\"half_scaled4\":"<<min_H4<<"}}\n";
}
