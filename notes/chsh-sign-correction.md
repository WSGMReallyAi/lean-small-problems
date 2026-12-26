# 扣去量子极限曲线后的首项

[任意预算稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/92bc8eba7bc26b865bea643c1f55dfbecab2cb29/notes/chsh-sign-limit.md)给出了整个相对缺口的渐近等价式。若极限曲线本身的缺口较大，整个等价式可能把有限规模修正完全淹没。本篇确定修正项本身的常数。

## 01　精确到小量级

仍是固定 Alice、无额外测试、允许共享随机性的 $(2,m)$ 伙伴菜单。仅考察最差保留比例取等的表。写 $p=\lceil m/2\rceil,\ q=\lfloor m/2\rfloor$，
$$a=2(1+\tau),\quad b=2(1-\tau),\quad
 h_r=ra+b,\quad l_r=a+(r-2)(a-b),$$
$$H=h_p+h_q,\quad N=p l_p+q l_q,\quad k=H/N.$$
假定 $0<\tau\le1$ 且 $\tau p\to\infty$，故最终有 $r l_r\ge h_r$，$k\to0$。$D_{\mathrm Q}$ 和 $D_{\mathrm{NS}}$ 分别为量子上确界和无信号最大原始距离。

**定理。** 在上述所有序列上
$$\boxed{1-\frac{D_{\mathrm Q}}{D_{\mathrm{NS}}}
 =\frac{k^2}{1-k+k^2}+(2+o(1))\frac{k}{\sqrt p}.}$$
同样覆盖有限维、空间张量积和交换算子模型。第一项使用有限菜单的准确参数。第二项在扣掉第一项后仍是等价首项。

当 $k\sqrt p$ 有界时，结论已由[两项损失稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/691d93a4ac29e0b976a88d86df5051c55e40ccdb/notes/chsh-sign-scales.md)推出，因为 $k^2=O(k/\sqrt p)$。新困难是 $k\sqrt p\to\infty$。在此情形中把第一项直接换成 $k^2$ 可能造成大于第二项的误差。

## 02　将有限损失分成三份

按[有限字母稿](https://github.com/WSGMReallyAi/lean-small-problems/blob/9e408d8363a5e8e2620fa2215df0d1db184ac781/notes/chsh-sign-finite.md)第 2–4 页记号，$\beta=1/k,\ X(\beta)=k(1-k)/(1-k+k^2)$。对单张取等表记
$$u=1-Ns,\quad x=Hs,\quad
 e=u-\frac{k^2}{1-k+k^2}=\beta(X(\beta)-x)\ge0.$$
只需研究 $k\sqrt p\to\infty$ 且 $e=O(k/\sqrt p)$ 的序列。否则不可能反驳待证下界。此时 $u\sim k^2$。

选支撑参数 $v$ 使 $D=1-2v=(2k-k^2)/(1-k^2)$，于是 $v\to1/2$，低角接触点是零。$F=Y+P_0-I,\ G=P_0-Y$，$S$ 是中心反射，$h(t)=\sqrt{v^2+Dt^2}$。记 $|F|$ 的谱分布为 $\mu$，并令
$$e_k(t)=\frac{t^2-k^2-(t-k)_+^2}{1-k^2},\quad
 f(t)=1-v-\frac{2k}{1+k}-h(t)+e_k(t).$$
把联合 Bell 分数缺口分为非负的三项
$$\delta_f=\int f\,d\mu,\qquad \delta_E=E-\int e_k\,d\mu,$$
$$\delta_C=\int h\,d\mu-\langle S((1-v)F+v G)\rangle.$$
令 $b_0=u-E-J\ge0$。代入前稿的恒等式得
$$[k+2v(1-k)]e=\delta_f+\delta_E+\delta_C+2v b_0.$$
所以每一项都是 $o(k^2)$。下界中 $\delta_E$ 用于支付字母识别代价，$\delta_C$ 与 $b_0$ 用于支付可允许的误点击，两笔没有重复计算。

## 03　中心错误率的系数趋于一

有绝对正常数 $c$ 使充分小的 $k$ 满足
$$f(t)\ge
 \begin{cases}
 c t^2,&0\le t\le k,\\
 c k t(1-t),&k\le t\le1.
 \end{cases}$$
第一段由 $f(0)=0$ 和关于 $t^2$ 的导数 $1/(1-k^2)-D/(2h(t))\to1$ 得到。第二段由 $f(k)\gtrsim k^2,\ f(1)=0$ 以及 $-f''(t)=Dv^2/h(t)^3\gtrsim k$，在两端连线加常数乘 $k(t-k)(1-t)$ 得到。

令 $S_*=((1-v)F+vG)/h(|F|)$。它相对字母组的错误概率是
$$J_*=\int\frac{D^2 t^2(1-t^2)}
 {2h(t)(h(t)+v+Dt^2)}\,d\mu\lesssim k\delta_f.$$
又 $\|(S-S_*)\psi\|^2/4\le\delta_C/(2v)$。三角不等式给
$$\sqrt J\le\sqrt{\delta_C/(2v)}+\sqrt{J_*},\qquad
 J\le(1+o(1))\delta_C+o(1)\delta_f.$$
最后一步可按 $\sqrt k$ 与其倒数拆开交叉项。

同组误点击总量 $V$ 满足 $V/(p-1)\le b_0+J$。代回第 2 页即得
$$\boxed{\delta_E+\frac V{p-1}\le(1+o(1))e.}\qquad (1)$$
此步需要中心测量近饱和带来的准确系数。单用 $J\le u$ 会把第一项的代价也分给误点击。

## 04　逐字母的平方和给出反比下界

谱的几乎全部质量落在 $[0,\varepsilon k]$，其中 $\varepsilon\to0$ 可随序列选择。确实，$E\le u=O(k^2)$，$e_k(t)$ 在 $[1/2,1]$ 至少为常数乘 $k$，其他处不低于 $-O(k^2)$，故高段质量 $O(k)$。$[k,1/2]$ 上用 $f\gtrsim k^2$。低段用 $\int_{[0,k]} t^2\,d\mu=o(k^2)$。

记该小区间的投影为 $\Pi$，$K=F/\max(k,|F|)$。按前稿符号，对组 $L$ 中字母 $i$ 令
$$d_L=\Pi P_L\psi,\quad b_L=\sigma_L K Y_L\psi,\qquad
 x_i=P_i\psi,\quad y_i=P_i b_L,\quad u_i=x_i-k y_i.$$
前稿第 4 页平方和给
$$\sum_i\big(\|M_i(kx_i-y_i)\|^2+\|(I-M_i)u_i\|^2\big)\le\delta_E,$$
$$\sum_i\|M_i(b_L-y_i)\|^2\le\delta_E,\qquad
 \sum_i\|\Pi M_i b_L\|^2\le\frac{\varepsilon^2}{1-\varepsilon^2}\delta_E.$$

考虑 $k\sum_i\operatorname{Re}\langle u_i,d_L\rangle\ge(1-o(1))k$。未点击部分至多 $k\sqrt{\delta_E}$。点击部分用
$$k M_i u_i=M_i(kx_i-y_i)+(1-k^2)M_i y_i.$$
第一项在 $P_i$ 内，总贡献至多 $\sqrt{\delta_E}$。第二项把 $y_i$ 写成 $b_L-(b_L-y_i)$。因 $\sum_i\|M_i d_L\|^2\le1+V$，两项总贡献至多
$$(1+o(1))\sqrt{\delta_E(1+V)}.$$
故 $\delta_E=o(k^2)$ 蕴含 $V\to\infty$ 且 $\delta_E V\ge(1-o(1))k^2$。由 (1) 及算术几何均值得到 $e\ge(2-o(1))k/\sqrt p$。

## 05　单组构造把两笔代价配成相等

以下上界对任何 $k\to0$ 适用。先考虑一个大小为 $r$ 的组，写 $d=h_r/(r l_r)$。取最接近 $r/(1+d\sqrt r)$ 的整数 $l$，记 $\gamma=l/r,\ g=1-\gamma$。则 $g/\gamma\sim d\sqrt r$。两块秩均趋于无穷，因为 $d\gtrsim1/r$。

在 $\mathbb C^r$ 取大块和小块，维数为 $r-l,l$，分别均分 Schmidt 平方质量 $w,1-w$。伙伴第一输入以大块报本组符号，第二输入测傅里叶基，仅报本组字母。中心总答本组。字母 $i$ 的归一化条件向量写成大块部分 $b_i^H$ 和小块部分 $b_i^L$。点击投影取以下向量的方向
$$n_i=(1-\kappa)b_i^H+b_i^L,\qquad
 w=\frac{\kappa}{1-\kappa+\kappa^2},\qquad 0<\kappa<1.$$
异组行不点击。$w$ 随 $\kappa$ 从零严格增加到一。记 $D_0=(1-\kappa)^2w+1-w$。和任意预算稿第 9 页一样，正确点击总率是 $(1-\kappa w)^2/D_0$，符号误点击率是 $(1-\kappa)^2w^2/(gD_0)$，从而
$$E(w)=\kappa w+\frac{(1-\kappa)^2w^2}{D_0}\frac\gamma g.$$
所有点击的概率之和再减去正确点击率，得
$$V(w)=\frac{(\gamma(1-\kappa)w-g(1-w))^2}{g\gamma D_0}.$$
这是两个谱块分别在字母测量和点击投影中的权重共同决定的。同一组的所有字母再均匀重标号。

## 06　先调权重，再合并两组

求 $w$ 满足
$$w-E(w)=d\big(1-E(w)-V(w)/(r-1)\big).\qquad (2)$$
令 $w_0=d/(1-d+d^2)$。当 $w\sim d$ 时有 $\kappa\sim d$，$w/g=o(1)$，因此
$$E(w)-\kappa w\sim d/\sqrt r,\qquad
 V(w)/(r-1)\sim d/\sqrt r.$$
去掉这两项后，(2) 左减右成为 $w-(1-d)\kappa(w)w-d$。它在 $w_0$ 为零，且在 $w\sim d$ 上导数趋于一。故原方程在 $w_0\pm 4d/\sqrt r$ 两端异号，取其中一根。由于 $(\kappa(w)w)'=O(d)$，所得单组损失为
$$u_r=E(w)+V(w)/(r-1)
 =\frac{d^2}{1-d+d^2}+(2+o(1))\frac d{\sqrt r}.$$

取 $s$ 及选择组 $L$ 的概率 $f_L$ 为
$$s^{-1}=\sum_L \frac{r l_r}{1-u_r},\qquad
 f_L=\frac{s r l_r}{1-u_r},\quad r=|L|.$$
在所选组执行上页策略。(2) 使该组增益恰为 $h_r s$。中心永不出错，跨组点击为零，同组交叉预算由 $u_r$ 定义饱和。因此[逐字母判据](https://github.com/WSGMReallyAi/lean-small-problems/blob/12febdf3a2ffcbcbdab52a982875498937ac8fc0/notes/chsh-sign-size.md)给出严格取等表。

总损失为 $\sum_L f_L u_r$。两组的 $d$ 均为 $k(1+O(1/p))$，故第一项替换成 $k$ 的误差为 $O(k^2/p)=o(k/\sqrt p)$。这完成上界和主定理。任意序列可抽取 $k\sqrt p$ 有界或趋于无穷的子列，故没有漏掉振荡情形。

**验证范围。** 本篇是纸笔证明，依赖前稿的谱平方和和两项损失稿的有限下界，尚未独立复核。
