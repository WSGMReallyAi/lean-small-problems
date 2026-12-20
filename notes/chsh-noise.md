# 带噪声的赤道 GHZ 联合分布

[13 页英文稿](chsh-noise.pdf) · [TeX](chsh-noise.tex) · [三人交互图](chsh-noise.html) · [Lean 版本](https://github.com/WSGMReallyAi/lean-small-problems/tree/9c2b817a6813175ffb4940a91006f51441342dfc) · [声明与公理](../scripts/chsh/noise.txt) · [上一稿](chsh-cube.md)

## 模型

$m\ge1$ 个接收者分别选角度，Alice 可以测整个赤道。所有输出都取 $\pm1$。给定单位复数 $x$ 和角度表 $\theta$，目标是二值完整联合律

$$
P_{tT}(a,b\mid x,\theta)=2^{-m-1}
\left(1+a\prod_i b_i\,t\operatorname{Re}(\bar x T_\theta)\right),\quad
T_\theta=e^{i\sum_j\theta_j},\quad 0\le t\le1 .
$$

这里的噪声是与均匀白噪声的混合。名单 $D$ 在模拟整张表之前确定。与输入无关的共享种子可以每次从中选一位量子伙伴。Alice 的测量满足线性 Clifford 关系。其他人只给本地响应，无通信。$E_D(t)$ 表示最坏输入下的最小总变差距离，$E_k^*(t)$ 是非空名单大小不超过 $k$ 时的最优值。接收者人数任意有限，设置集可以无限。

## 一个精确判据同时处理三种问题

取任意有限子菜单和其上满足 $\sum_\theta|f_\theta|\le1$ 的复权重。令

$$
u_f=\operatorname{Re}\sum_\theta \bar f_\theta T_\theta,\qquad
h_{D,f}=\max_{j\in D}\max_{d_i}\sum_y
\left|\sum_{\theta:\theta_j=y}\bar f_\theta\prod_{i\ne j}d_i(\theta_i)\right|.
$$

这里每个 $d_i$ 是只依赖自己设置的符号函数。定理 1 给出

$$
2E_k^*(t)=\min_{1\le|D|\le k}\sup_f [tu_f-h_{D,f}]_+,\quad
t_D=\inf_{u_f>0}\frac{h_{D,f}}{u_f},\quad
t_k^*=\max_{1\le|D|\le k}t_D.
$$

这也是误差容限下最少名额的判据。给定 $\delta$，找能同时满足所有 $tu_f\le h_{D,f}+2\delta$ 的最小名单。名单不能看过检验后再换。证明先由奇偶矩和随机翻转把 TV 半径变成向量一致距离的一半，再对可行凸集与误差球之和做分离。无限菜单由有限限制的紧性得到。这个刻画精确，但一般情形需做优化。

**名单外人员可单独消去。** 按模 $\pi$ 对每位名单外人员的不同轴排序，设 $L_i$ 为所有相邻角隙半角的正弦和，含最后一个闭合角隙，无限菜单取有限限制的上确界。命题 5 证明 $t_D=\tau/\prod_{i\notin D}L_i$，其中 $\tau$ 是只保留名单内人员时的切换阈值。记 $L=\prod L_i$。若每个外部菜单各自等间距且有限，整条曲线满足 $2E_D(t)=d_{\rm in}(tL)/L$。这里 $d_{\rm in}$ 是名单内的向量距离，参数超过 1 时仍是几何距离。

## 任意菜单的窄角度一致展开

取 $\alpha_i$ 为模 $\pi$ 角距离下菜单直径的一半，用弧度。令

$$
 A=\sum_i\alpha_i,\quad C=\sum_{i\notin D}\alpha_i,\quad
 S=\sum_{\substack{i<j\\i,j\in D}}\alpha_i\alpha_j,\qquad W=C+2S .
$$

可见度 $t>0$ 时把目标除以 $t$，相当于将可用策略质量从 1 放宽为 $1+\lambda=1/t$。在名单内的符号立方体上定义

$$
 g(\sigma)=\sum_{\substack{i<j\\i,j\in D}}\alpha_i\alpha_j(1-\sigma_i\sigma_j),
 \quad B=\max g,\quad
 \mathcal L=\operatorname{cone}\{1\pm\prod_{i\in J}\sigma_i:J\subseteq D,\ |J|\text{ 为偶数}\}.
$$

$B$ 是名单内最大分组乘积的两倍。定义

$$
 R_D(\eta)=\min_{h\in\mathcal L}\|g-\eta+h\|_\infty,\qquad
 F_D(C,\lambda)=\min_{0\le v\le C}
 \sqrt{R_D(\lambda-v)^2+(C-v)^2}.
$$

**定理 2。** 当 $A\le1/4$，所有 $0<t\le1$ 同时满足

$$
\left|\frac{2E_D(t)}t-F_D(C,\lambda)\right|\le6AW,\qquad
(1-A)W\le\frac1{t_D}-1\le(1+4A)W .
$$

$t=0$ 恒可精确模拟。常数不随人数和菜单大小变化。首项 $F_D$ 恰好在 $\lambda\ge W$ 时为零。实际阈值有余项，首项为零本身不足以推出实际误差为零。

- **纯态。** $\lambda=0$ 时恢复上一稿的分段函数。$C\le B$ 时为 $\sqrt{B^2+C^2}$，否则为 $(B+C)/\sqrt2$。
- **至多两位候选人。** $R_D(\eta)=[B-\eta]_+$。若 $C\le B-\lambda$，则 $F_D=\sqrt{(B-\lambda)^2+C^2}$。否则 $F_D=[B+C-\lambda]_+/\sqrt2$。
- **三位候选人。** $R_D(\eta)=\max(0,B-\eta,S-\eta/2)$。全员三人时直接取 $C=0$。这多出的一段说明只用纯态首项不能预测带噪曲线。
- **名额为 $k$。** 令 $C_k$ 为删去最大 $k$ 个角宽后的剩余和。用全体接收者的 $S_*,R_*$ 和外部参数 $C_k$ 构造 $W_k=2S_*+C_k$ 与 $F_k=F_*(C_k,\lambda)$。第 8 页证明 $F_k-28AW_k\le2E_k^*(t)/t\le F_k+8AW_k$。取最宽的 $k$ 位达到上界。这里是加性近似，双设置的精确阈值另有严格的选人结论。

### 证明的关键

上界先用角宽比例选人，按幂级数控制相位乘积与单人指数平均之差。二阶项为加权平方差。在内部角度上，直接插值端点会多出一项，逐人收缩活动向量正好抵消它。高阶项在可实现策略所需的质量范数中也小，因此可通过增加有限噪声预算把残差精确消掉。下界对实锥问题做对偶，再把每个对偶方向提升为对完整策略有效的检验。名单外人员同步选两端，把种子分成同号与变号两类。检验的实部和虚部分别利用奇偶字符和变号预算。

## 刚超过精确阈值

二设置时，$s_i=\sin(2\alpha_i)$，$\gamma_D=1/t_D$，由上一稿

$$
\gamma_D^2=\frac12\prod_i(1+s_i)\left(1+\prod_{i\in D}\frac{1-s_i}{1+s_i}\right).
$$

定理 4 进一步给出精确右斜率。假设各半角宽严格正，$\gamma_D>1$。令 $n=|D|$，$\gamma_{\rm in}$ 为只有名单内人员时的阈值倒数，则

$$
E_D'(t_D+)=\frac{\gamma_D}{2N_D},\qquad
N_D=\begin{cases}
2^{(m-1)/2}&n\text{ 为奇数},\\
2^{m/2-1}\sqrt{\prod_{i\in D}(1+s_i)}/\gamma_{\rm in}&n\text{ 为偶数}.
\end{cases}
$$

名单人数为奇数时，刚超过阈值的一段区间内恰好线性。关键在于上一稿的耦合在每条合格边上都有正质量，因而对称化后的支撑方向唯一。区间长度依赖角度。对二设置任意噪声，还可用第 3 页的严格界 $[t\gamma_D-1]_+/(2N_D)\le E_D(t)\le[t-t_D]_+/2$。

**三人对照。** 两组轴夹角分别为 $(6°,3°,0°)$ 和 $(3°,3°,3°)$，均允许全员切换。取 $\varepsilon=\pi/120$，$t=1/(1+5\varepsilon^2)$。第一组阈值约 0.997275873，能精确模拟。第二组阈值约 0.995916570，代入第 11 页等角线性区间得到 $E_D(t)\approx0.00016773189$。第一组的零角宽人员可直接消去。交互图前两个按钮复现这组例子。

## Lean 范围与复现

[Noise](../LeanSmallProblems/CHSH/SharedNoise.lean) 从有限菜单的物理模型证明完整联合 TV 与所有连续线性检验的等价，包括名额、零容差与凸插值。方向空间允许任意有限实维。有限混合按整张 Born 表进行，每个分支的策略空间为 Type 0。有限菜单上一般种子不扩大凸包的解释和无限菜单扩张属纸笔。

[Profile](../LeanSmallProblems/CHSH/SharedProfile.lean) 核验两人标量优化和零点，以及三人四格问题给定多边形不等式后的判据。符号锥识别、定理 2、推论 3、定理 4 和命题 5 的整体证明在正文。全仓构建和两个新模块内核重放通过，9 条声明仅用标准公理。既有 Erdos677 的 sorry 不在这些证明的依赖中。本轮未完成独立复核、人工核对或针对新定理的查新，前期[文献比较](chsh-cube-audit.md)不涵盖新结果。

在仓库根目录通过 Bash 执行。工具链和依赖以 lean-toolchain 及 lake-manifest.json 为准。

~~~sh
lake build
lake env lean scripts/chsh/Noise.lean | diff -u scripts/chsh/noise.txt -
lake env leanchecker -v LeanSmallProblems.CHSH.Shared{Noise,Profile}
~~~
