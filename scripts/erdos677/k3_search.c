// 外部探索程序（非 Lean 证明）：搜索 X^3 - X = 2(Y^3 - Y)，2 ≤ Y ≤ 1e8 的整数解。
// 编译：gcc -O2 -o k3 k3_search.c -lm
#include <stdio.h>
#include <math.h>
typedef __int128 i128;
int main(){ // X^3-X = 2(Y^3-Y), 搜 Y 到 1e8
  for(long long Y=2; Y<=100000000LL; Y++){
    i128 t=(i128)2*((i128)Y*Y*Y - Y);
    long double c=cbrtl((long double)t);
    long long X=(long long)c;
    for(long long x=X-2;x<=X+2;x++){ i128 v=(i128)x*x*x-x; if(v==t) printf("X=%lld Y=%lld\n",x,Y);}
  }
}
