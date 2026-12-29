# Erdős 677 · 排除整个二倍带

2026-12-29。接[二倍位置极值](erdos677-hit-anchor.md)与[方向整除](erdos677-alignment.md)。这一分支有终止证明。全篇用 $x,y$ 表示早、晚起点。

**结论。** 对任意整数 $k\ge 2,\ 0\le x,\ x+k\le y$，
$$
 \boxed{-k\le y-2x\le 2k\quad\Longrightarrow\quad M_x\ne M_y,}
 \qquad M_z=\operatorname{lcm}(z+1,\ldots,z+k).
$$
$k=1$ 显然。证明有两种短接方式。[此前核对的 Kapre 预印本](erdos677-literature.md) §3 报告碰撞必有 $y\ge179k+10$，还有有理方向分离结论。采用其高度下界和下文 §1 的粗界 $y+1<64k$ 就够。这里另给不用该预印本有限计算的论证，用已发表的最小公倍数估计、素数间距记录、已有的小起点 Lean 定理闭合。没有声称这是新的文献排除范围。

## 1　准确的未对齐项数

写 $P(y)=\prod_{j=1}^k(y+j)$，$L_b=\operatorname{lcm}(1,\ldots,b)$，$G=\gcd(M_x,M_y)$。先只要求
$$
 P(y)\le(k-1)!\,G. \tag{1}
$$
这对相等是必要的。取互素正整数 $u,v$，精确方向 $u(x+i)=v(y+j)$ 的命中写成 $x+i=vz,\ y+j=uz$。所有 $z$ 形成长度 $a$ 的连续区间，首项 $z_0+1$。取 $B\ge a$，要求全部 $|u(x+i)-v(y+j)|\le B$。则
$$
 G\mid L_B\binom{z_0+a}a,\qquad
 u^a a!\prod_{\text{晚段未命中}}(y+j)\le(k-1)!L_B. \tag{2}
$$
证明。共同素数幂若在非对齐格出现，就不超过 $B$。在对齐格则整除 $z$。引用 [DirectionSieve.interval_dvd](../LeanSmallProblems/Erdos677/DirectionSieve.lean)，连续 $a$ 项的最小公倍数整除 $L_a\binom{z_0+a}a$，故第一式成立。第二式将 $P(y)$ 中的命中项乘成 $u^a a!\binom{z_0+a}a$，代入 (1) 后约分得到。空命中时二项式为一。这里仅用大小已经能消去命中区间，未用任何单向整除。

以下取 $u=2,v=1$，令 $d=k-a$。由
$$
 a=\min(x+k,\lfloor(y+k)/2\rfloor)-\max(x,\lfloor y/2\rfloor)
$$
可见 $2a\le k+1$。二倍带保证上式非负。代入两端可取
$$
 B=k+2d-1\le4d,\qquad
 2^a a!(y+1)^d\le(k-1)!L_B . \tag{3}
$$
用 [Rosser–Schoenfeld](erdos677-jet-obstruction.md) 的 $L_B\le8^{B/2}$，以及 $(k-1)!/a!\le k^{d-1}$，即得 $y+1<64k$。下面证明足以接上本库小范围核验的更紧界。

## 2　未命中项占至少三分之二

设 $d\ge 2k/3$，记 $\lambda=(k+a)/(2k)=1-d/(2k)\le 2/3$。对 $a+1,\ldots,k-1$ 用算术几何平均得
$$
 \frac{y+1}{k}
 \le16\lambda\left(\frac{2^{(k-3)/2}}{\lambda k}\right)^{1/d}
 \le\frac{32}{3}\max\left(1,\left(\frac{2^{(k-3)/2}}{2k/3}\right)^{3/(2k)}\right).
$$
第二步使用 $\lambda^{1-1/d}$ 随 $\lambda$ 非减。右边始终小于 $(32/3)2^{3/4}<18$。在 $2\le k\le17$，还可用
$$
 \frac{5k}{18}-\frac32\le\log_2(2k/3)
$$
把最后的 $2^{3/4}$ 换成 $2^{1/3}$，于是 $y+1<14k$。所引对数式由右减左为凹函数，检查两个端点即可。

## 3　未命中项占不到三分之二

此处使用相等。取 $h=\lfloor k/2\rfloor$，晚段至少含 $h$ 个奇数，取前 $h$ 个。任一奇数项 $w$ 的每个素数幂因子都整除某个早段项 $x+i$，从而整除 $2(x+i)-w$。此差非零且绝对值不超过 $B$，所以 $w\mid\operatorname{odd}(L_B)$，其中 odd 表示奇部。

这 $h$ 个奇数的乘积除以它们的最小公倍数，整除 $\operatorname{odd}((h-1)!)$。事实上每个奇素数幂 $q$ 的命中位置两两相隔 $q$ 的倍数，扣去首次后至多有 $\lfloor(h-1)/q\rfloor$ 个。因此
$$
 (y+1)^h\le\operatorname{odd}((h-1)!)\operatorname{odd}(L_B)
 \le\frac{h!}{2^{h-1}}\frac{2\cdot8^{B/2}}{B+1}. \tag{4}
$$
这里 $\nu_2((h-1)!)=h-1-s_2(h-1)$，$s_2$ 是二进制一的个数，$2^{s_2(h-1)}\le h$。$L_B$ 的二部至少为 $(B+1)/2$。

对 $\log t$ 用梯形求积的凹性方向，有 $\log(h!)\le\int_1^h\log t\,dt+\frac12\log h$，即 $h!\le e\sqrt h(h/e)^h$。又 $8^{B/2}/(B+1)$ 对 $B\ge1$ 递增。现 $B<7k/3-1$。若 $k=2h$，代 $B=14h/3-1$ 到 (4) 的上界得
$$
 (y+1)^h\le (64h/e)^h\,\frac{12e}{14\sqrt{8h}}<(24h)^h.
$$
若 $k=2h+1$，代 $B=(14h+4)/3$ 得
$$
 (y+1)^h\le(64h/e)^h\,\frac{48e\sqrt h}{14h+7}
 <(24h)^h\,\frac{10}{\sqrt h}. \tag{5}
$$
当 $h\ge6$，$(1+5/(3h))^h\ge(23/18)^6>10/\sqrt6$，故 $y+1<24h+40$。当 $3\le h\le5$，用 $(1+5/(2h))^h\ge(11/6)^3>10/\sqrt3$ 得 $y+1<24h+60\le180$。$h=2$ 时 (5) 直接给 $y+1<144$。$h=1$ 时 $B\le4$，由奇数项整除 $L_4$ 即够。

## 4　终止与文献依赖

合并以上各段可知，若碰撞，则
* $k\le13$ 时 $y\le186$，故 $2x\le y+k\le199$。由仓库已有的 [erdos_677_k_le_30_n_le_100](../LeanSmallProblems/Erdos677.lean) 排除，它只限制早起点和长度，对晚起点没有上界。
* $14\le k\le17$ 时 $y<14k$。$k\ge18$ 时 $y<18k$。两段都推出 $y\le k^2,\ y<18k$，由[低高度素数幂覆盖](erdos677-low-gap.md) §1 排除。具体地，$y<2^{64}$ 时用 [Visser §2](https://arxiv.org/abs/1812.02762) 记录的有限区间结果及上述旧笔记列出的例外素数幂。$y\ge2^{64}$ 时用 [Dusart 命题 6.8](https://arxiv.org/abs/1002.0442)。两者均给出晚段有一个素数幂，超过早段全部项，不能整除 $M_x$。没有借用无限范围的 Andrica 猜想。

[LeadBand](../LeanSmallProblems/Erdos677/LeadBand.lean) 的 direction、size、geometry、band、odd 直接验证任意方向的共同部分整除、删项后幂界、二倍几何和实际奇数项整除。finish 从显式给定的区间界和素数幂存在性接到原题不等。§§2、3 的实数估计、奇数项联合损耗和外部间距结果未在 Lean 完整形式化。没有重新运行小起点核验或外部枚举。编译和公理核对见[本轮汇总](erdos677-lead-price.md) §6。

这个终止只用于覆盖上述整条带。任意方向的 (2) 并未把所有输入送进该带。$u,v$ 同时增大时，$B$ 可能大到使 (2) 失去排除力。没有取得对所有方向的统一覆盖，不能靠依次尝试有理斜率得出原题结论。
