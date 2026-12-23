#include <cstdio>
#include <cstdlib>
int main(){const int n=16; int s[n]={},b[n],d[n],w[n][n];for(int j=0;j<n;j++) {b[j]=-1;d[j]=1;for(int k=0;k<n;k++)w[j][k]=__builtin_parity(j&k)?-1:1;}s[0]=-n;bool seen[32]={}; long long total=1;for(int j=0;j<n;j++)total*=3;for(long long i=0;i<total;i++){int m=0;for(int k=0;k<n;k++)m+=abs(s[k]);if(m<2*n&&!seen[m]){seen[m]=1;printf("mass %d: ",m);for(int k=0;k<n;k++)printf("%d,",b[k]);puts("");fflush(stdout);}int j=0;while(j<n&&(b[j]+d[j]>1||b[j]+d[j]<-1)){d[j]=-d[j];j++;}if(j==n)break;for(int k=0;k<n;k++)s[k]+=d[j]*w[j][k];b[j]+=d[j];}}
