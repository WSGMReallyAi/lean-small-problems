# Erdős 677 的负号二次曲线分母

这是[联立 Pell 方程的负号分支](erdos677-pell-joint.md)在有理参数已经恢复后的纸笔推论。下述分母限制本身不需要高度下界、实际周期或最小公倍数相等。它还可用于[按第三极小值放大](erdos677-curve-step.md)的整数，最后才用 $J$ 的大小。

## 1. 输入和结论

记 $C=k^2-1,\ n=8(k^2-4),\ k\ge5$。从负号分支取非零整数 $D,K,J$、正整数中心 $X,Y$ 和整数 $R,S,u_0,Q$，其中 $u_0$ 是原叉积的首坐标。记
$$
 a=Cn,\quad b=5CJ+3nK,\quad c=5CJ-3nK,\qquad
 \delta=4a^2D,\quad p=b^2+\delta>0,\quad q=c^2+\delta>0 .
$$
令 $u=-K/(10CJ)$，$T=SX-bu$。这里 $T$ 是所引 §4 的 $T_0$，下文的 $d$ 不表示 $pq$ 的平方根。所用的负号分支等式为
$$
 \begin{gathered}
 RY-SX=K,\qquad QK=S^2+DY^2,\qquad u_0K=R^2+DX^2,\\
 \eta^2=q/p,\qquad r=(p\eta-bc)/\delta,\qquad
 \eta(2aDX^2+\delta u)-(2aDY^2-\delta u)=(\eta b-c)T,\\
 5CJ^2=n(9K^2+4C^2D).
 \end{gathered}                                                   \tag{1}
$$
恢复出非零既约分数 $l=i/s$，$s>0$。写 $z=1+l^2,\ d=i^2+s^2$，故 $\gcd(d,s)=1$。使用
$$
 \begin{gathered}
 r=1+2l^2,\quad Y^2-X^2-2lXY=4au z=-2b_0i/(15s^2),\\
 b_0=3nK d/(Ji)\in\mathbb Z,\qquad
 b_0^2=5C(nd+5Cs^2),\qquad s^2\mid20Cn .
 \end{gathered}                                                   \tag{2}
$$
最后两项可由 $9n^2K^2z^2=5CJ^2l^2(nz+5C)$ 和中心式得到。确实 $b_0$ 的平方为整数，中心式乘 $15s^2$ 得 $s\mid 2b_0$，从而 $s^2\mid 20Cnd$。

**结论。** 在 (1)–(2) 下，有绝对常数使
$$
 \boxed{s^5\ll Cn|J|.}                                           \tag{3}
$$
特别地，$|J|\ll k^4P$ 时 $s\ll k^{8/5}P^{1/5}$，包括 $P=1$ 的情形。证明不假定 $d$ 与 $n$ 互素。

## 2. 恢复两个整数线性式

置
$$
 \zeta=\frac K{4au z}=-\frac{5J}{2nz},\qquad
 \theta=\frac{3K}{2Cl}.
$$
从 $(r\delta+bc)^2=pq$ 得
$$
 \delta(r^2-1)+2rbc=b^2+c^2,\quad (br-c)^2=4l^2zp,\qquad
 \eta b-c=\delta(br-c)/p\ne0.
$$
把 $Y^2=X^2+2lXY+4au z$ 代回 (1) 中关于 $T$ 的式子，常数项为
$u(\eta p-bc+\delta-2\delta z)=0$。除以 $(\eta b-c)X$ 得
$$
 S=\frac{2aD(\eta-1)}{\eta b-c}X-\frac{4aDl}{\eta b-c}Y
 =\zeta X+(l\zeta-\theta)Y .
$$
第一项化简用
$$
 \frac{2aD(\eta-1)}{\eta b-c}
 =\frac{2\delta l^2-b(b-c)}{2a(br-c)}
 =-\frac{b+c}{4az},
$$
最后一步正是 $\delta(r^2-1)+2rbc=b^2+c^2$。第二项系数化为 $-(br-c)/(4al z)$。由 $K=\zeta(Y^2-X^2-2lXY)$ 立刻有
$$
 \boxed{S=\zeta(X+lY)-\theta Y,\qquad R=\zeta(Y-lX)-\theta X.}    \tag{4}
$$
由 (1)–(2) 还得
$$
 D=\frac{5J^2(nz-5Cl^2)}{4Cn^2z^2}=\theta^2-z\zeta^2 .
$$
因此 $S^2+DY^2=-\zeta K-2\theta YS$，$R^2+DX^2=\zeta K-2\theta XR$。这给出两个后面所需的整性约束
$$
 \boxed{Q=-\zeta-\frac{3YS}{Cl},\qquad u_0=\zeta-\frac{3XR}{Cl}.}       \tag{5}
$$

## 3. 整性强制 $J$ 带有分母因子

任取整除 $s$ 的素数，写 $v$ 为对应的赋值，$v(0)=+\infty$。记
$$
 f=v(C),\quad e=v(n),\quad \alpha=v(s)>0,\quad j=v(J),\quad
 h=\min(v(X),v(Y)).
$$
有 $\min(f,e)\le v(24)$，且 $2\alpha\le v(20)+f+e$。

若 $e\ge f$，则由 (1) 有
$$
 2j\ge e-f-v(5)\ge 2\alpha-2f-v(100).
$$
故 $j\ge\alpha-v(240)$。

若 $f>e$，因 $v(i)=v(d)=0$，由 (2) 有
$$
 \beta:=v(b_0)=(f+e+v(5))/2,\qquad v(K)=j+\beta-v(3n).
$$
由定义得到
$$
 v(\zeta)=j+2\alpha+v(5)-v(2)-e\ge-v(48),\qquad
 v(\theta)=j+\alpha-f+\beta-v(2)-e < v(\zeta)-\alpha .
$$
这里严格不等式用 $2\beta=f+e+v(5)$ 及 $f>e$。若 $v(Y)=h$，则 (4) 中 $\theta Y$ 的赋值严格小于另两项，所以 $v(S)=v(\theta)+h$。若 $v(X)=h$，同理 $v(R)=v(\theta)+h$。在两种情形分别用 (5) 中 $Q$ 或 $u_0$ 的整性，得
$$
 v(3)+2h+\alpha-f+v(\theta)\ge-v(48).
$$
另一方面，由 (2) 中的中心等式，
$$
 2h-\alpha\le v(Y^2-X^2-2lXY)=v(2)+\beta-v(15)-2\alpha .
$$
消去 $h$，代入 $v(\theta)$ 和 $2\beta$，得到
$$
 j\ge f-\alpha-v(48)\ge \alpha-v(48\cdot24\cdot20).
$$
合并两种情形，即得 $s\mid (48\cdot24\cdot20)J$。这个证明对 $2,3,5$ 同样适用。

## 4. 第二个互素约束

把 $s$ 中 $f>e$ 的各素数的完整幂乘在一起，记作 $s_C$，令 $s_n=s/s_C$。由 $2\alpha\le v(20)+f+e$ 及 $\min(f,e)\le v(24)$，
$$
 s_C^2\mid480 C,\qquad s_n^2\mid480 n.
$$
又 $d\mid J b_0$，且 $g=\gcd(d,b_0)$ 满足 $g\mid 5C$。事实上，若某一素数满足 $v(d),v(b_0)>v(5C)$，则 $v(s)=0$，$v(nd)>v(5Cs^2)$，(2) 给出 $v(b_0)=v(5C)$，矛盾。因此 $g\mid 5C$，而 $\gcd(g,s_C)=1$，故
$$
 g s_C^2\mid 2400 C,\qquad d/g\mid J .
$$
因 $d/g$ 与 $s$ 互素，§3 给出 $sd/g\mid (48\cdot24\cdot20)J$。最终
$$
 |J|\gg sd/g\gg s^3s_C^2/C\gg s^5/(Cn).
$$
这就证明了 (3)。本文新增部分未形式化。
