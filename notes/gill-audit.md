# Gill 的两段串、字母表扩张和复现方法

## 审核范围

[Gill v4](https://arxiv.org/pdf/2402.13376v4) 第 2、4–5 页的两个最小值和矩阵乘法方向见 [SourceAudit.lean](../scripts/gill/SourceAudit.lean)。对固定正间隔，主结果回答问题 1.4 的相应部分。对任意非空串的零间隔问题，另见 [Kjos-Hanssen 定理 1.2](https://arxiv.org/pdf/2607.26275v1) 的三状态上界。这里没有提出首创性主张。

第二轮独立 AI 静态审查对照了 v4、六页稿、7afdece 的九个主模块和 Check、2aa78e9 的 SourceAudit 以及所附日志，未发现固定正间隔结论的实质性错误。审查者未自行运行 Lean。原 [第二轮文本](gill-review2.txt) 记录历史版本。下文的统一量词和定量两状态证明在该次审查之后加入。

### 固定正间隔的常数

[GillGrowth](../LeanSmallProblems/GillGrowth.lean) 中的 `Gill.two_runs_uniform` 先固定 $0<δ<1$，再取 $C>0,N$，最后才选择字母表、不同字母 $a,b$ 和 $n≥N$。上下界为

$$
\frac{(\log n)^2}{2688\log\log n}
\le A_{P,δ}(a^n b^n)\le C\frac{(\log n)^2}{\log\log n}.
$$

`Growth.lower_uniform`、`Growth.upper_uniform` 把字母表参数移到了渐近阈值之后。旧接口仍可用。脚本中的 `GillReview.gill_uniform` 直接对有限字母表和 Gill 的双重最小值证明同样的不等式，另保证 $N>0$。

## 命题 4.8 与两状态构造

v4 第 25–26 页命题 4.8 取 $f_1(x)=c$。按读入顺序，$01$ 和 $11$ 都得到 $c$。任何以 1 结尾的串都有这个分数，因此该参数选择无法见证唯一最大值。[作者主页稿](https://nowheredense.github.io/PFAcomplexity.pdf) 中相应的命题 4.11 取 $f_1=b/2$，也有相同问题。

命题的非空情形可修复。$n=m=0$ 时没有竞争串。v4 定义 1.1 的最小值需要补约定，主页稿按目标本身的分数计算，此时一状态全接受机器已经足够。以下定理均明确限定适用范围。

### 这台机器的精确分差

第二轮审查提供了仿射构造。以下推导把分差估计改为可取等号的公式，并允许两段不同长度。取 $0<r<1$，$q=r^n$，初始接受态概率为 1。每个字母对应的转移矩阵第一列为 $(f(1),f(0))^T$，另一列逐行取补数。取

$$
f_a(x)=rx,\qquad f_b(x)=r^2x+(1-r^2)q/2,\qquad f_c(x)=0\quad(c\notin\{a,b\}).
$$

当 $n>0$ 时，截距等于审查报告中的 $r(1-r)(r^{n-1}+r^n)/2$。设 $D=(1-r)^2/2$。所有映射单调不减。按竞争串的最后一位归纳。

* 读完前 $j≤n$ 个 $a$，最优值为 $r^j$，领先其他等长串至少 $r^jD$。归纳起点为空串，无竞争者。第 $j+1≤n$ 位选错时，最强的错误选择得分至多为 $f_b(r^j)$。代入 $q≤r^{j+1}$ 得 $f_a(r^j)-f_b(r^j)≥r^{j+1}D$。末位相同时，前缀分差乘以 $r$。
* 进入第二段时，最优值 $x$ 始终在 $[0,q]$ 内，因为 $f_b(q)≤q$。此时 $f_b(x)-f_a(x)≥qD$。最后一位为 $b$ 时前缀分差乘以 $r^2$。因此 $a^nb^m$ 领先每个竞争串至少 $r^{n+2m}D$。
* 若 $n≥1$，取竞争串 $a^{n-1}b^{m+1}$。第 $n$ 位分差恰好为 $qD$，其后共同读 $m$ 个 $b$。因此上述下界正好取到。它只给出这台机器的精确分差，未对所有两状态机器优化。

[GillSmallGap](../LeanSmallProblems/GillSmallGap.lean) 的 `score_eq` 证明了矩阵语义与仿射迭代一致，`margin` 控制全部竞争者，`attained` 给出达到下界的等长异串。`two_runs_zero` 对 $n+m>0$ 得出最小值恰为 2。

对 $m=n≥1$，取 $r=1-1/(2n)$，Bernoulli 不等式给出 $r^n≥1/2$。所以

$$
\operatorname{gap}_M(a^nb^n)=\frac{r^{3n}}{8n^2}≥\frac1{64n^2}.
$$

`two_runs_small` 证明 $0≤δ<1/(64n^2)$ 时最少恰为两状态。严格上端点不能从这个估计中删除，例如 $n=1$ 时该机器的分差恰为 $1/64$。一状态机器在所有串上同分。

[变化间隔稿 A+](gill-shrinking.pdf) 在 $u=n\sqrt δ$ 上提出统一分类。本定理覆盖 $u<1/8$。A+ 第 1 页的两个独立生存位可按偏移平方给出衰减，再配合模数分支处理近邻。这里的两状态结论只保证一个全局最小分差，未替代该组合论证，也没有验证 A+ 的矩阵幂差下界。

## 猜想 4.15 的单独核验

以 v4 第 34 页为准，原字母表至少二元，扩张用嵌入 $e$ 表示。

| 声明 | 范围和结论 |
| --- | --- |
| Gill.alphabet_independent | 对每个状态数，零间隔可行性在扩张前后等价 |
| Gill.states_alphabet_independent | 直接给出零间隔最小状态数相等 |
| Gill.transfer | $δ≥0$ 时原表可行可推出扩张后 $δ/2$ 可行 |
| Gill.two_iff | 字母表至少三元且 $δ≥0$ 时，$ab$ 两状态可行当且仅当 $δ<1/2$ |
| Gill.separation | $1/2≤δ<1$ 时，$ab$ 从二元表的 2 状态变为至少三元表的 3 状态 |

[字母表脚本](../scripts/gill/Alphabet.lean) 单独打印五项的类型及公理。对非一元原表，$0<δ<1/2$ 的一般分离问题未由此解决。主页稿的一元例外及版本差异见 [Gill 笔记](gill.md)。

## 单一版本复现

在本文件所在提交的仓库根目录执行。所需 Lean 版本见 lean-toolchain，Mathlib 由 lake-manifest.json 锁定为 31ce06eaadf4a200c0e1407c5f10953cf606b8f8。该版确有 Mathlib.Basic.Real.Basic，Mathlib.Data.Real.Basic 为已弃用的转发模块。第二轮 PDF 第 54 页和固定版 Gill.lean 第 3 行一致。

```sh
lake build LeanSmallProblems.GillGrowth LeanSmallProblems.GillSmallGap
lake env lean scripts/gill/Check.lean
lake env lean scripts/gill/SourceAudit.lean
lake env lean scripts/gill/Alphabet.lean
lake env lean scripts/gill/SmallGap.lean
```

四份脚本依次报告 13、10、5、6 项公理依赖，共 34 项，每项均为 `[propext, Classical.choice, Quot.sound]`。本地复编复用了已锁版本的依赖缓存，项目模块从空输出目录构建。A+ 四页稿不在这些检查中。
