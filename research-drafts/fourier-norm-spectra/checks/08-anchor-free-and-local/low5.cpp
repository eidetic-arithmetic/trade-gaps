#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <queue>
#include <cassert>
using A=std::array<int8_t,16>;
uint32_t code(A a){uint32_t v=0; for(int i=0;i<16;i++){int s=0;for(int j=0;j<16;j++)s+=__builtin_parity(i&j)?-a[j]:a[j];assert(s%16==0&&s/16>=-1&&s/16<=1); v=v*3+s/16+1;}return v;}
// use ternary function codes for orbit detection; direct Walsh inverse once per entry
A fromcode(uint32_t v){A b{};for(int j=15;j>=0;j--){b[j]=int(v%3)-1;v/=3;}return b;}
uint32_t enc(const A&b){uint32_t v=0;for(auto x:b)v=v*3+x+1;return v;}
A fwht(A b){for(int s=1;s<16;s*=2)for(int i=0;i<16;i+=2*s)for(int j=0;j<s;j++){int x=b[i+j],y=b[i+j+s];b[i+j]=x+y;b[i+j+s]=x-y;}return b;}
int main(){FILE*f=fopen("low4.bin","rb");A a;std::vector<A> all;std::vector<A> reps;std::vector<bool> seen(43046721,false);while(fread(&a,1,16,f)==16){all.push_back(a);}fclose(f);for(auto a:all){uint32_t k=code(a);if(seen[k])continue;reps.push_back(a);std::queue<uint32_t> q;q.push(k);seen[k]=true;auto add=[&](const A&b){uint32_t k=enc(b);if(!seen[k]){seen[k]=true;q.push(k);}};int c=0;while(!q.empty()){auto b=fromcode(q.front());q.pop();c++;A t=b;for(int i=0;i<16;i++)t[i]=-b[i];add(t);for(int j=0;j<4;j++){for(int i=0;i<16;i++)t[i]=b[i^(1<<j)];add(t);for(int i=0;i<16;i++)t[i]=(i>>j&1)?-b[i]:b[i];add(t);for(int l=0;l<4;l++)if(l!=j){for(int i=0;i<16;i++)t[i]=b[i^((i>>l&1)<<j)];add(t);}}}printf("orbit %zu: %d mass ",reps.size(),c);int m=0;for(int x:a)m+=abs(x);printf("%d\n",m);}
bool found[32]={};for(auto a:reps)for(auto b:all){int m=0;for(int j=0;j<16;j++)m+=std::max(abs(a[j]),abs(b[j]));if(m<32&&!found[m]){found[m]=true;auto af=fwht(a),bf=fwht(b);printf("MASS %d: ",m);for(auto x:af)printf("%d,",x/16);for(auto x:bf)printf("%d,",x/16);puts("");}}}
