# 两组量子上界的无谱分解证明

给定两组投影、一个中心测量、每字母一个点击测量，怎样用伙伴侧的同一个算子代换中心测量？这里给出显式的有限步递推。[量子稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/45c995841c5eff3f8216110830985279e1ad1fd3/notes/chsh-sign-quantum.md)第 3 页用闭包投影解决这一问题。以下替代证明可在不完备实内积空间中使用。

## 01　所需的转移

令 $Y,P$ 为伙伴的两个正交投影，不要求彼此交换。写
$$F=Y+P-I,\qquad G=Y-P.$$
展开得到 $FG=-GF,\ F^2+G^2=I$。中心用自伴收缩 $S$，与 $Y,P$ 交换。

**定理。** 对每个 $n\ge0$ 存在由 $Y,P$ 构成、次数至多 $2n$ 的自伴收缩 $K_n$，使每个单位向量 $v$ 和所有这样的 $S$ 都有
$$\langle Sv,Fv\rangle\le\langle K_nv,Fv\rangle+\varepsilon
 \quad\left(\varepsilon>0,\ n>\frac4{\varepsilon^2}\right).$$
$K_n$ 不依赖 $v$、$S$ 或任何点击测量，且保持一切与 $Y,P$ 同时交换的算子。这里比较的是一个方向的期望值，只保证所示上界。此递推不能直接作为一般带噪预测的有效词长。

**与形式化的对应。** SharedSignWalk 的 Motion 用 $F,G$ 的自伴、反交换及能量恒等式作前提。SharedSignTransfer 中 Motion.walk_error 给出步数，Motion.transfer 消去误差。SharedSignMotion 从一对测量直接建立这些前提。

## 02　一个带符号的递推

记 $A=I+F,\ B=I-F$。对累积偏移 $r\in\mathbb R$，先置 $K_0(r)=I$ 若 $r\ge0$，否则取 $-I$。然后定义
$$4K_{n+1}(r)=A K_n(r+1)A+B K_n(r-1)B-2G K_n(-r)G.$$
取 $K_n=K_n(0)$。第三项中两个负号配合 $GF=-FG$。

自伴性和与其他测量交换的性质都由归纳得到。又
$$\|Ax\|^2+\|Bx\|^2+2\|Gx\|^2=4\|x\|^2.$$
若上一层是收缩，对内积 $\langle K_{n+1}(r)x,y\rangle$ 的三项分别用 $2|\langle K_n(u)x',y'\rangle|\le\|x'\|^2+\|y'\|^2$，得到
$$2\langle K_{n+1}(r)x,y\rangle\le\|x\|^2+\|y\|^2.$$
代 $y=K_{n+1}(r)x$ 就得收缩性。

**控制剩余偏移。** 写 $R(c,r)x=cFx-rx$，$w=R(c+1,r)x$。三种下一步的剩余向量分别为
$$A(w-x),\qquad B(w+x),\qquad -Gw.$$
平方范数按 $1,1,2$ 求和不超过
$$4(\|R(c,r)x\|^2+\|x\|^2).$$
这是因为交叉项合计为 $-8\langle w,Fx\rangle$，而 $w-Fx=R(c,r)x$。

## 03　误差归纳

对任意 $h\ge0$ 及实数 $c,r$，证明
$$\begin{aligned}
 &h(c+n)\langle Sx-K_n(r)x,Fx\rangle\\
 &\quad\le(h^2+n)\|x\|^2+\|R(c,r)x\|^2.
\end{aligned}$$
归纳实际只要求 $S$ 收缩且与 $F,G$ 交换。$n=0$ 时，
$$r\langle Sx-K_0(r)x,x\rangle\le0.$$
于是可将左侧第二个向量 $cFx$ 换成 $R(c,r)x$ 取上界。用 $\|Sx-K_0(r)x\|\le2\|x\|$ 再配方即得。

递推一步时，将归纳假设分别用于
$$\begin{aligned}
 (c+1,r+1,Ax,S),\\
 (c+1,r-1,Bx,S),\\
 (c+1,-r,Gx,-S).
\end{aligned}$$
按 $1,1,2$ 加权再除以四。$A,B$ 与 $F$ 交换，$G$ 与 $F$ 反交换。故左侧恰是所需的下一层。右侧的第一项由能量恒等式保持，三项剩余平方由第 2 页最后一式控制，归纳闭合。

代 $c=r=0$、$\|x\|=1$、$h=2/\varepsilon$，误差至多 $1/h+h/n$，得到第 1 页结论。

**代价。** 这里的步数是递推深度。按相同的 $(n,r)$ 合并子表达式时只有二次量级的不同节点。展开成不交换词时并没有给出二次项数的保证。

## 04　同一算子给出所有切线

沿用量子稿的两组。记 $P_G$ 为组投影，$P_i$ 为字母投影，$Y_G$ 为相应的第一输入符号投影。单位向量为 $v$。写 $\sigma_G$ 为两组的正负号。令
$$x_i=P_i v,\qquad y_i=\sigma_G P_i K_n Y_G v.$$
求和得 $\sum_i\langle x_i,y_i\rangle=\langle K_n v,Fv\rangle$，且 $\sum_i\|x_i\|^2=1,\ \sum_i\|y_i\|^2\le1$。字母点击投影 $M_i$ 与伙伴测量交换。

对任意 $0<t\le1$，将 $\|t M_i x_i-M_i y_i\|^2$ 和 $\|(I-M_i)(x_i-t y_i)\|^2$ 相加。因为
$$\sum_i\big(\|(I-M_i)x_i\|^2+\|M_i y_i\|^2\big)\le E,$$
其中 $E$ 为本组符号误点击加字母漏报，求和再用第 1 页定理得
$$2tT\le E+(2-E)t^2,\qquad T=\langle Sv,Fv\rangle.$$
$t=\sqrt2-1$ 直接给 $T-E\le\sqrt2-1$。在 $0\le T,\ E\le1$ 时，$t=1$ 给 $T\le1$，再用 $t=T/(2-E)$ 得 $T^2+(1-E)^2\le1$。零情形直接成立。

**核验范围。** SharedSignDisk 中 Pair.read_tangent、Pair.joint_max、Pair.disk 已从两组投影和中心交换性证明上述三式。四个模块共 41 项，构建、公理审计与内核重放通过。依赖至多为标准三公理。一般表归约、投影扩张及量子取等构造仍属纸笔。
