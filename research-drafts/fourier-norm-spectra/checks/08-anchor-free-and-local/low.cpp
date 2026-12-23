#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
int main(){const int n=16; int s[n]={},b[n],d[n],w[n][n];for(int j=0;j<n;j++) {b[j]=-1;d[j]=1;for(int k=0;k<n;k++)w[j][k]=__builtin_parity(j&k)?-1:1;}s[0]=-n;int counts[32]={}; long long total=1;for(int j=0;j<n;j++)total*=3; FILE*f=fopen("low4.bin","wb"); for(long long i=0;i<total;i++){int m=0;for(int k=0;k<n;k++)m+=abs(s[k]);if(m<2*n){counts[m]++; int8_t a[n];for(int k=0;k<n;k++)a[k]=s[k];fwrite(a,1,n,f);}int j=0;while(j<n&&(b[j]+d[j]>1||b[j]+d[j]<-1)){d[j]=-d[j];j++;}if(j==n)break;for(int k=0;k<n;k++)s[k]+=d[j]*w[j][k];b[j]+=d[j];}fclose(f);for(int i=0;i<32;i++)if(counts[i])printf("%d %d\n",i,counts[i]);}
