# 677 的间距平方检验能否在所有行上同时成立

2026-12-29。接[间距定位反馈第 20 份的核对](erdos677-inquiry.md)、[两行合并](erdos677-two-carriers.md)与[首次覆盖归约](erdos677-return.md)。另见同轮[反射与第四位回信](erdos677-ternary.md)。本页的例子均为真实正整数区间，均有不同的最小公倍数。**没有得到原题的反例或完整证明。**

## 1. 结论与量词

令 $M_x=\operatorname{lcm}(x+1,\ldots,x+k)$，$P_x=\prod_{i=1}^k(x+i)$，$f_x=P_x/M_x$，$L_j=\operatorname{lcm}(1,\ldots,j)$。令 $y=x+d$，$g=\gcd(f_x,f_y)$，$A=f_x/g,\ B=f_y/g,\ D=B-A$。本页下标从零起，$X_i=x+1+i$，$0\le i<k$。行余量
$$
 E_i=BX_i-A(X_i+d)=DX_i-Ad.
$$

**反向构造。** 任取 $k\ge4$、整数 $Q\ge1$ 和 $H\ge0$。存在同一个重叠起点 $w$，令 $a=w+1$，$k-2\le a\le k$，$M_w=M_{w+1}$。存在下列两种窗口对，每对有自己的 $x,d,(q_i)$。

| 第一次放大的两行 | 同时实现的高度 | 比较结果 |
| --- | --- | --- |
| 前两行 | $ad<x+1,\quad x+k<(a+1)d$ | $M_y>M_x$ |
| 后两行 | $(a+k-2)d<x+1,\quad x+k<(a+k-1)d$ | $M_y<M_x$ |

两种构造都满足以下全部条件。

- $d>H+k^2$，$x\equiv w,\ d\equiv1\bmod QL_{2k}$。实际损耗分别等于 $f_w,f_{w+1}$，$A<B$，$B/A=(a+k)/a$。两段的最小公倍数都与 $M_w$ 模 $QL_{2k}$ 同余。
- $d=\prod_i q_i$，$q_i>H$ 且两两互素，
  $$
  \gcd(X_i,d^2)=\gcd(X_i+d,d^2)=q_i .
  $$
  每个 $p\mid d$ 在两侧都只命中同一行，指数均为 $v_p(d)$。这也给出 $\gcd(M_x,d^2)=\gcd(M_y,d^2)=d$。
- $0<E_i<kBd$ 且 $q_i^2\mid E_i$。对每个 $t\mid d$，只要 $\gcd(t,M_x)\mid X_i$，就有 $t^2\mid E_i$，包括任意可由这一行承载的合数。并且
  $$
  ABd^2\mid\prod_i E_i,\qquad M_y\equiv M_x\bmod d^2,\qquad
  M_y\not\equiv M_x\bmod d^3.
  $$
- 所有 $p\mid Qd$ 的完整最高指数在两段相等。仍有 $p,p'\nmid Qd$ 分别见证两个严格相反的指数比较。因而这两组窗口中早晚段都互不整除。

Lean 主入口 [GapBoundary.opposite](../LeanSmallProblems/Erdos677/GapBoundary.lean)，其中 Test 的 run 字段是 [GapWindow.Profile](../LeanSmallProblems/Erdos677/GapWindow.lean)。取 $Q$ 为任意事前指定有限素数集的乘积，即使再加入事后才知道的全部间距素因子，上述相等和两种比较方向仍同时可实现。两组共用损耗和低位，**没有**共用同一个精确高度、间距或整表因子数值。它们排除了单凭所列检验的通过推出矛盾的可能，不能排除使用更精确的高度、其他平移或全表非对角信息。

## 2. 为什么全表只能直接读出平方精度

对任意非负序列 $E_i$ 写 $F(t)=\prod(E_i+t)$。有非负整数 $S,T$ 使
$$
 F(Ad)=F(0)+AdS,\qquad F(Bd)=F(0)+Bd(S+DdT).
$$
初始 $S=T=0$。添入 $E$ 时更新为
$$
 S'=F(0)+(E+Ad)S,\qquad T'=S+(E+Bd)T .
$$
由此 $A F(Bd)+D F(0)=B F(Ad)+ABDd^2T$。在真实窗口中只需 $k>0,\ A<B$ 及 $E_0\ge0$。代入 $F(Ad)=D^k P_x,\ F(Bd)=D^k P_y$ 并约去 $D$，得到**精确余项**
$$
 \boxed{\prod_i E_i=AB\bigl[d^2T+gD^{k-1}(M_x-M_y)\bigr].}
$$
[GapExpansion.balance、precision](../LeanSmallProblems/Erdos677/GapExpansion.lean) 用无减法的等式保留两种符号。若发生碰撞就必有 $ABd^2\mid\prod E_i$，对未发生碰撞的正余量窗口，该整除等价于
$$
 gD^{k-1} M_x\equiv gD^{k-1} M_y\bmod d^2.
$$
当 $d$ 与权重互素时恰为两段模 $d^2$ 同余。构造中 $d$ 与 $k!$ 以及 $A,B,D$ 互素，且每行已有 $q_i^2\mid E_i$，因此整表检验自动成立，见 [GapPrecision.joint](../LeanSmallProblems/Erdos677/GapPrecision.lean)。若只知道平方整除，不能把 $k$ 项的乘积直接除以 $d^k$ 得到整数，也不能删掉等式中的 $T$。

## 3. 一次平移同时保持整张表

用未约分系数 $a,a+k$，写 $Z_i=kX_i-ad=z+ki$。先取 $j\le k$ 为最大的奇数，$a=2j-k$，$w=a-1$。重叠两段替换的端点是 $a$ 和 $2j$。前段含 $j$ 和偶数 $2(j-1)$，后段含 $2a$，所以 $M_w=M_{w+1}$。起始 $d=1,\ z=(k-1)a,\ q_i=1$。此时 $4z>k^2$。

选相邻两项 $s,s+k$。若 $4s>k^2$，则 $s(s+k)$ 非平方。否则 $r^2=s(s+k)$ 会有 $s\le r$ 且 $2r+1\le2s+k$，平方即矛盾。由 [MirrorRatio.pell](../LeanSmallProblems/Erdos677/MirrorRatio.lean) 得到
$$
 R^2-s(s+k)t^2=1,\qquad U=R+(s+k)t,\quad V=R+st.
$$
可以要求 $R\equiv1,\ t\equiv0$ 模任意正整数 $M$，并让 $U>V$ 大于给定界。具体先让原 Pell 解的第二坐标是大倍数，再将该解平方。于是

$$
 W=s(U^2-1)=(s+k)(V^2-1)>0,\quad z'=z+W,\quad d'=dUV.
$$
把对应两行的 $q_i$ 分别乘上 $U,V$。两行的平方整除由等式直接保留。令 $M$ 为旧 $d^2$ 与所有需保留的模数的共同倍数，则其余各行也保持平方整除，$z,d$ 保持指定同余。逐行选相邻伙伴，有限步后所有 $q_i>H$。这里的有限步是构造的终止，与原题排空无关。

第一次选定相邻两项 $s_0,s_0+k$ 后，所有 $Z_i/d$ 严格落在这两个原值之间。原因是 $s(UV-1)<W<(s+k)(UV-1)$，两边余量至少可用 $sU(U-V),(s+k)V(U-V)$ 控制，选择 $V>k^2$ 足以盖过全表跨度。以后每次平移，$(Z_i+W)/(dUV)$ 是 $Z_i/d$ 与 $W/(d(UV-1))$ 的加权平均，仍在这一带。形式化用交叉相乘，见 [GapPell.move](../LeanSmallProblems/Erdos677/GapPell.lean) 与 [GapTable.keep、fill、finish](../LeanSmallProblems/Erdos677/GapTable.lean)。

保持 $z+ad$ 被 $k$ 整除并取 $x+1=(z+ad)/k$。起始模数包含 $k$ 倍的 [RelayLift.modulus](../LeanSmallProblems/Erdos677/RelayLift.lean) 及 $kQL_{2k}$，就能保住真实损耗和指定同余。由于 $aB=(a+k)A$，有 $aE_i=AZ_i$。又 $d$ 与 $a,k,a+k$ 及所有非零行距互素，因此可从 $q_i^2\mid Z_i$ 还原约分后的平方整除及精确最大公因数。见 [GapCarrier.exact_rows、squares、every](../LeanSmallProblems/Erdos677/GapCarrier.lean)。

第一次取前两行或后两行可得 §1 的两个高度带。比较各项 $1+d/X_i$ 并用
$$
 (a+k)(a+1)^k<a(a+2)^k,\qquad
 a(a+k-1)^k<(a+k)(a+k-2)^k
$$
即可判定两种方向。[GapSeed](../LeanSmallProblems/Erdos677/GapSeed.lean) 分别从长度四、三归纳这两个不等式。

## 4. 为何能强制第三次幂失败

最后再平移前两行。旧间距为 $r$，旧首行为 $s>0$，新间距 $d=rUV$，有 $sU^2+k=(s+k)V^2$。令 $t=k(x+2)=ad+(s+k)V^2$。存在只依赖 $k$ 的 $C>0,\ J\ge0$，对所有 $x$ 有
$$
 k^kP_x\equiv-Ct-Jt^2\pmod{t^3}.
$$
事实上前三个带尺度因子的乘积为 $t^3-k^2t$。以后每乘 $t+b$，有 $(C,J)\mapsto(bC,C+bJ)$，两个系数不会变号。

若 $M_y\equiv M_x\bmod V^3$，由 $af_y=(a+k)f_x$ 得 $aP_y\equiv(a+k)P_x\bmod V^3$。把上一式分别用于 $t,t+kd$，两者都被 $V$ 整除。一次项消去共同部分，约掉 $V^2$ 得
$$
 kC(s+k)\equiv kJa(a+k)r^2 U^2\pmod V .
$$
乘 $s$，利用 $sU^2\equiv-k\bmod V$，得到
$$
 V\mid kC(s+k)s+k^2Ja(a+k)r^2.
$$
右端是选最后一组乘子**以前**就确定的正整数。让 $V$ 更大即得矛盾。因 $V\mid d$，模 $d^3$ 必然失败。这是有独立内容的第三层检验。它证明的是可以构造失败者，尚未排除其他通过三次检验的配置。见 [GapCubic.shape、obstruction、failure](../LeanSmallProblems/Erdos677/GapCubic.lean)。

## 5. 直接用于真实首次覆盖的正向结论

对任意正整数 $X,Y$，若 $d>1,\ \gcd(d^2,X)=d,\ Y\equiv X\bmod d^2$ 且 $Y=Xv$，则 $v\equiv1\bmod d$。所以
$$
                    Y<dX \quad\Longrightarrow\quad Y=X .
$$
窗口中 $k\ge4,\ k^2\le d,\ (k-2)d<x+1,\ f_x\le f_y$ 足以推出 $M_y<dM_x$。逐项有 $P_y/P_x<(1+1/(k-2))^k$，用 §3 的第二个幂不等式取参数 $1,k-1$，再乘最后一项即可得此幂小于 $k^2$。因此在该范围且 $\gcd(d^2,M_x)=d$ 的真实全覆盖上，模 $d^2$ 相等与精确相等**等价**。见 [GapCover.quotient、upper、close](../LeanSmallProblems/Erdos677/GapCover.lean)。

这给出两项判断。

- 若还知道模 $d^3$ 不等，便与全覆盖冲突。§1 例子正好如此。由反向的大小界亦排除反向整除。
- 对同一范围内假设已经全覆盖的对象，再提高到模 $d^3,d^4,\ldots$ 而没有独立失败证据，无法逐步缩小模 $d^2$ 的幸存集。平方一过，就已经相等。缺少的是迫使平方检验失败的独立理由。若 $\gcd(d^2,M_x)\ne d$，约分后一般读到的是 $d^2/\gcd(d^2,M_x)$，不能直接套用这里的门槛。

## 6. 同一早段、同一标号，能换到真实全覆盖吗

**可以换到远处。** [GapReplay.same、realize](../LeanSmallProblems/Erdos677/GapReplay.lean) 证明，对任意 $k\ge4,Q\ge1,H\ge0$，可令 §1 中的早段 $x>H$。保持此 $x$、原来的晚段损耗 $f_{x+d}>f_x$ 和旧间距 $d$，给任意高度下界，能在它以上找到 $z>x+d$ 满足
$$
 f_z=f_{x+d},\quad z\equiv x+d\bmod d^3,\quad M_z\equiv M_{x+d}\bmod d^3,
$$
$$
 M_z=M_xv,\qquad v\ge2,\qquad
 v\equiv1\bmod Q,\qquad v\equiv1\bmod d,\qquad v\not\equiv1\bmod d^2 .
$$
这里 $v$ 为覆盖商。原来 $M_x\nmid M_{x+d}$，现在 $M_x\mid M_z$，标号始终相同。

**证明。** 预先取 $S=$ RelayLift.modulus$(k,1,QL_{2k})$，对 §1 输入 $S$。两段在每个 $p\mid Sd$ 的最高指数相同，故 $\gcd(M_x,Sd^3)\mid M_{x+d}$。由 [ReturnClass.lift](../LeanSmallProblems/Erdos677/ReturnClass.lean) 可在晚段模 $Sd^3$ 的类中任意高处取得真实覆盖。这个模数足以保留损耗以及 $M$ 模 $QL_{2k}d^3$ 的值。由于 $\gcd(M_x,QL_{2k})\mid L_{2k}$，约去 $M_x$ 后得 $v\equiv1\bmod Q$。由 $\gcd(M_x,d^2)=d$ 又得 $v\equiv1\bmod d$。若 $v\equiv1\bmod d^2$，因 $d\mid M_x$ 就有 $M_z\equiv M_x\bmod d^3$，与 §4 冲突。

**保留了什么。** $z-x$ 与 $d$ 模 $d^3$ 同余，所以所有旧间距素数的间距指数和旧行上的平方检验仍保持。$z-x$ 是新的间距，可能有新的素因子。这里没有要求新间距的所有素因子都通过，也没有保住首次性或近处高度。$Q$ 要在选 $x,d$ 之前指定。不能把“每个有限精度可另取一组参数”换成“同一组参数可在全部精度下成立”。

## 7. 路线取舍、查重与验证

- 独立的全表恒等式与 Pell 构造给出了平方检验的能力边界。仍需检验真实覆盖在实际高度上的相容性，尤其是 $y<4(x+k)$、$f_y>f_x$ 且确为该标号首次覆盖时。证明没有将此前高阶辅助多项式给出的全格大小下界、所有非对角条件或最窄实根高度带一并实现。
- [反射回信](erdos677-ternary.md)的模 81 条件能在同一间距上强迫严格超出，已排除相应的实际标号。新判据没有覆盖任意 $k$。两个结果合起来，建议优先比较**该标号下最早代表**与连续积的临界高度，或对同一覆盖提供商必非一的独立余数证据。只反复提高预先固定的精度，或把同一标号移到远处，均缺少一般终止证明。
- 复用了 [MirrorRatio.pell](../LeanSmallProblems/Erdos677/MirrorRatio.lean) 和 Mathlib 的正 Pell 解、精确周期、全覆盖投影与升高。本地题库中 formal-conjectures 的 677 仍为题目陈述。通过 alphaXiv 核对了 [Kapre 的原文](https://www.alphaxiv.org/abs/2612.disjoint-blocks-equal-least-common-multiples)和[长度六预印本](https://www.alphaxiv.org/abs/2611.least-common-multiples-six-consecutive-integers)。前者的分离和格子估计以同值为假设，后者限固定长度。未将二者当作本轮证明前提。Exa、Liner 没有可用额度，直接访问原题页返回 403，本轮没有核实网页最新状态，也不作首创断言。
- Lean 4.37.0-rc1。两页共新增 17 个模块，接入 [All](../LeanSmallProblems/Erdos677/All.lean)。独立运行 `lake build LeanSmallProblems.Erdos677.All` 通过。逐条 `#print axioms` 去重后 95 条新增定理或引理均只依赖标准公理的子集，未引用原题占位证明。通过 `lmcp` 调用 Lean MCP 的 `lean_diagnostic_messages`，所有新增模块及统一入口均返回成功、完整、未超时且诊断列表为空。各批次客户端在结果全部返回后清理异步连接时记录 `Event loop is closed`。主文件 [erdos_677](../LeanSmallProblems/Erdos677.lean#L64) 的原有 `sorry` 仍在。没有运行来稿程序或另行搜索数值例子。无新增独立复核或人工核对。
