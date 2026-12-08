module

public import Mathlib

/-!
# 共轭类大小之积的下界（arXiv:2612.10552）

Louai Harouni，*Commuting pairs and Harada numbers of finite nilpotent groups*，
[arXiv:2612.10552](https://arxiv.org/abs/2612.10552)（v1，2026-12-03）。

记 `N = |G|`，`k = k(G)` 为共轭类个数，`C(G) = ∏_{K ∈ Cl(G)} |K|`，
`D(G) = ∏_{χ ∈ Irr(G)} χ(1)`，Harada 数 `h(G) = C(G)/D(G)`。论文的主定理（Theorem 1.1）：
`D(G) ≤ (N/k)^{k/2} ≤ C(G)`，任一处取等当且仅当 `G` 交换。右边的不等式即 Hida–Kiyota 对
`p`-群提出、并认为对所有有限群成立的类大小不等式。

## 本文件的结果（无 `sorry`、无 `native_decide`）

**无条件的部分（只涉及共轭类）**：
* Lemma 2.1：`lemma_2_1_fst`、`lemma_2_1_snd`、`card_commPairs`，以及式 (3) 的计数形式
  `card_commPairs_fst_eq`、`card_commPairs_snd_eq`（概率形式见 `lawFst_eq`、`lawSnd_eq`）。
* Proposition 2.2：`prop_2_2`（`C(G)^{-2/k} ≤ M(G) ≤ k/N`）、`prop_2_2_strict`（不交换时都严格）。
* **Theorem 1.1 的类大小部分**：`theorem_1_1`（`(N/k)^{k/2} ≤ C(G)`）、`theorem_1_1_lt`、
  `theorem_1_1_eq_iff`（取等当且仅当交换）；整数形式 `pow_le_mul_sq`（`N^k ≤ k^k C(G)²`）、
  `pow_eq_mul_sq_iff`。
* Corollary 2.3 的前两式：`M_eq_q`、`cor_2_3`。
* Proposition 3.2 的类大小部分：`classSizeProd_prod`、`card_conjClasses_prod`；
  Corollary 3.1 的类大小部分：`classSizeProd_eq_prime_pow`。
* Proposition 4.1 的类大小一侧：`mutualInfo_eq`（`I(X;Y) = (2/k) log C(G) − log(N/k)`），
  以及 `mutualInfo_nonneg`、`mutualInfo_eq_zero_iff`。
* §5 的例子（类大小一侧）：`k(D₈) = 5`、`|Ω| = 40`、`C(D₈) = 8`、`M(D₈) = 19/40`、
  `q(D₈) = 19/25`、`8^{-2/5} < 19/40 < 5/8`（有限计算用 `decide +kernel`）。

**条件形式（特征标一侧）**：Mathlib 没有 `Irr(G)` 与次数平方和公式，这里把论文用到的特征标
理论事实写成假设 `IsDegreeFamily G d`（见该节说明），在此假设下证明：Theorem 1.1 的次数部分
`degree_le`、`degree_eq_iff`、`theorem_1_1_full`、`degree_lt_classSizeProd_iff`
（不交换时 `h(G) > 1`）；Corollary 2.3 第三式 `cor_2_3_harada`；Proposition 3.2 `prop_3_2`；
Corollary 3.1 `cor_3_1`；Proposition 4.1 `klDiv_eq`、`prop_4_1`。

**未形式化**：Corollary 3.3（幂零群的 Harada 猜想 II；需要直积的特征标与 Sylow 分解）；
§4 中经 Cambie–Dong–Mazzamurro 定理的另一证明；互信息非负及"为零当且仅当独立"的一般事实
（这里对本例直接证明了 `I ≥ 0` 与 `I = 0 ↔ G` 交换）；§5 例子中的特征标部分
（`D(D₈) = 2`、`h(D₈) = 4`、`h(D₈ × C₃) = 64`）。

## 与论文的差别

* "`G` 交换"写成 `∀ x y : G, Commute x y`。
* 式 (3) 的概率写成计数（`#{(x,y) ∈ Ω : x = x₀} · a(x₀) = N`）和边缘分布 `lawFst`、`lawSnd`。
* `q(G)` 按论文证明中的公式定义为 `Σ_{(x,y) ∈ Ω} 1/(k² a(x) a(y))`，并证明这些权重在 `G × G`
  上总和为 1（`sum_univ_sampling`）。
* 熵用自然对数，`entropy P = −Σ P log P`；`(X, Y)` 取值于 `G × G`（论文同）。
-/

@[expose] public section

open Finset

namespace ClassSizeProduct

-- `Ω` 与各种计数都要判定 `Commute x y`，Mathlib 中没有相应的可判定实例；本文件统一用经典
-- 可判定性（所有定理的陈述都不依赖具体的可判定实例，只有 §5 的例子另用 `DecidableEq`）。
set_option linter.style.openClassical false
open scoped Classical

variable {G : Type*} [Group G]

/-! ### 定义 -/

/-- 共轭类大小 `a(x) = |x^G|`。 -/
noncomputable def classSize (x : G) : ℕ := Nat.card (ConjClasses.mk x).carrier

variable (G) in
/-- `C(G) = ∏_{K ∈ Cl(G)} |K|`（每个共轭类贡献一个因子）。 -/
noncomputable def classSizeProd : ℕ := ∏ᶠ K : ConjClasses G, Nat.card K.carrier

variable (G) in
/-- 有序交换对的集合 `Ω = {(x, y) ∈ G × G : xy = yx}`。 -/
noncomputable def commPairs [Fintype G] : Finset (G × G) :=
  univ.filter fun p => Commute p.1 p.2

theorem mem_commPairs [Fintype G] {p : G × G} : p ∈ commPairs G ↔ Commute p.1 p.2 := by
  simp [commPairs]

/-! ### 轨道–稳定子 -/

/-- `a(x) · |C_G(x)| = |G|`。 -/
theorem classSize_mul_card_centralizer [Finite G] (x : G) :
    classSize x * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  rw [classSize, ← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer, Subgroup.nat_card_centralizer_nat_card_stabilizer, mul_comm,
    Subgroup.card_mul_index]
  exact Nat.card_congr ConjAct.toConjAct.toEquiv.symm

theorem classSize_pos [Finite G] (x : G) : 0 < classSize x := by
  have := classSize_mul_card_centralizer x
  have : 0 < Nat.card G := Nat.card_pos
  rcases Nat.eq_zero_or_pos (classSize x) with h | h
  · simp_all
  · exact h

theorem classSize_dvd [Finite G] (x : G) : classSize x ∣ Nat.card G :=
  ⟨_, (classSize_mul_card_centralizer x).symm⟩

theorem classSize_eq_of_mk_eq {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    classSize x = classSize y := by
  rw [classSize, classSize, h]

theorem card_carrier_mk (x : G) : Nat.card (ConjClasses.mk x).carrier = classSize x := rfl

/-- `#{y : xy = yx} = |C_G(x)|`。 -/
theorem card_filter_commute [Fintype G] (x : G) :
    #(univ.filter fun y => Commute x y) = Nat.card (Subgroup.centralizer {x}) := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact ⟨Commute.symm, Commute.symm⟩)

theorem card_filter_commute' [Fintype G] (y : G) :
    #(univ.filter fun x => Commute x y) = Nat.card (Subgroup.centralizer {y}) := by
  rw [← card_filter_commute]
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; exact Commute.symm_iff

theorem card_centralizer_eq [Finite G] (x : G) :
    Nat.card (Subgroup.centralizer {x}) = Nat.card G / classSize x :=
  Nat.eq_div_of_mul_eq_right (classSize_pos x).ne' (classSize_mul_card_centralizer x)

/-- 共轭类 `K` 作为 `ConjClasses.mk` 的纤维，元素个数为 `|K|`。 -/
theorem card_fiber [Fintype G] (K : ConjClasses G) :
    #(univ.filter fun x : G => ConjClasses.mk x = K) = Nat.card K.carrier := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext x; simp [ConjClasses.mem_carrier_iff_mk_eq]

/-- `a(x) = 1` 当且仅当 `x` 在中心里。 -/
theorem classSize_eq_one_iff [Finite G] {x : G} : classSize x = 1 ↔ ∀ y, Commute x y := by
  rw [classSize, Nat.card_coe_set_eq, Set.ncard_eq_one]
  constructor
  · rintro ⟨a, ha⟩ y
    have h1 : x ∈ (ConjClasses.mk x).carrier := ConjClasses.mem_carrier_mk
    have h2 : y * x * y⁻¹ ∈ (ConjClasses.mk x).carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
        isConj_iff]
      exact ⟨y, rfl⟩
    rw [ha, Set.mem_singleton_iff] at h1 h2
    have h3 : y * x * y⁻¹ = x := h2.trans h1.symm
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  · intro h
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨ConjClasses.mem_carrier_mk, fun z hz => ?_⟩⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hz
    obtain ⟨c, hc⟩ := hz
    have : c * z = c * x := by rw [← (h c).eq, ← hc, inv_mul_cancel_right]
    exact mul_left_cancel this

theorem classSize_one [Finite G] : classSize (1 : G) = 1 :=
  classSize_eq_one_iff.2 fun y => Commute.one_left y

/-! ### 对 `Ω` 按坐标求和 -/

theorem sum_commPairs_fst [Fintype G] {R : Type*} [AddCommMonoid R] (f : G → R) :
    ∑ p ∈ commPairs G, f p.1 = ∑ x, Nat.card (Subgroup.centralizer {x}) • f x := by
  rw [commPairs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← sum_filter, sum_const, card_filter_commute]

theorem sum_commPairs_snd [Fintype G] {R : Type*} [AddCommMonoid R] (f : G → R) :
    ∑ p ∈ commPairs G, f p.2 = ∑ y, Nat.card (Subgroup.centralizer {y}) • f y := by
  rw [commPairs, sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← sum_filter, sum_const, card_filter_commute']

theorem prod_commPairs_fst [Fintype G] {R : Type*} [CommMonoid R] (f : G → R) :
    ∏ p ∈ commPairs G, f p.1 = ∏ x, f x ^ Nat.card (Subgroup.centralizer {x}) := by
  rw [commPairs, prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun x _ => ?_
  dsimp only
  rw [← prod_filter, prod_const, card_filter_commute]

theorem prod_commPairs_snd [Fintype G] {R : Type*} [CommMonoid R] (f : G → R) :
    ∏ p ∈ commPairs G, f p.2 = ∏ y, f y ^ Nat.card (Subgroup.centralizer {y}) := by
  rw [commPairs, prod_filter, Fintype.prod_prod_type_right]
  refine prod_congr rfl fun y _ => ?_
  dsimp only
  rw [← prod_filter, prod_const, card_filter_commute']

/-- 对一个共轭类 `K` 求 `|C_G(x)|` 之和得 `|K| · (N / |K|) = N`。 -/
theorem sum_card_centralizer_class [Fintype G] (K : ConjClasses G) :
    ∑ x ∈ univ.filter (fun x : G => ConjClasses.mk x = K), Nat.card (Subgroup.centralizer {x}) =
      Nat.card G := by
  obtain ⟨x₀, rfl⟩ := ConjClasses.mk_surjective K
  rw [sum_congr rfl (g := fun _ => Nat.card G / classSize x₀), sum_const, card_fiber,
    card_carrier_mk, smul_eq_mul, Nat.mul_div_cancel' (classSize_dvd x₀)]
  intro x hx
  rw [mem_filter] at hx
  rw [card_centralizer_eq, classSize_eq_of_mk_eq hx.2]

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1**（第一坐标）：第一坐标落在共轭类 `K` 中的交换对恰有 `N` 个。 -/
theorem lemma_2_1_fst [Fintype G] (K : ConjClasses G) :
    #((commPairs G).filter fun p => p.1 ∈ K.carrier) = Nat.card G := by
  have := sum_commPairs_fst (G := G) (fun x => if x ∈ K.carrier then (1 : ℕ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [card_filter, this, ← sum_filter, ← sum_card_centralizer_class K]
  congr 1; ext x; simp [ConjClasses.mem_carrier_iff_mk_eq]

/-- **Lemma 2.1**（第二坐标）：第二坐标落在共轭类 `K` 中的交换对恰有 `N` 个。 -/
theorem lemma_2_1_snd [Fintype G] (K : ConjClasses G) :
    #((commPairs G).filter fun p => p.2 ∈ K.carrier) = Nat.card G := by
  have := sum_commPairs_snd (G := G) (fun x => if x ∈ K.carrier then (1 : ℕ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [card_filter, this, ← sum_filter, ← sum_card_centralizer_class K]
  congr 1; ext x; simp [ConjClasses.mem_carrier_iff_mk_eq]

/-- **Lemma 2.1**：`|Ω| = N k`（Mathlib 的 `card_comm_eq_card_conjClasses_mul_card`）。 -/
theorem card_commPairs [Fintype G] : #(commPairs G) = Nat.card (ConjClasses G) * Nat.card G := by
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    commPairs]

/-- Lemma 2.1 的式 (3)（以计数形式）：第一坐标等于 `x` 的交换对有 `N / a(x)` 个。 -/
theorem card_commPairs_fst_eq [Fintype G] (x : G) :
    #((commPairs G).filter fun p => p.1 = x) * classSize x = Nat.card G := by
  have := sum_commPairs_fst (G := G) (fun y => if y = x then (1 : ℕ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  rw [card_filter, this, mul_comm, classSize_mul_card_centralizer]

/-- Lemma 2.1 的式 (3)（以计数形式）：第二坐标等于 `x` 的交换对有 `N / a(x)` 个。 -/
theorem card_commPairs_snd_eq [Fintype G] (x : G) :
    #((commPairs G).filter fun p => p.2 = x) * classSize x = Nat.card G := by
  have := sum_commPairs_snd (G := G) (fun y => if y = x then (1 : ℕ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  rw [card_filter, this, mul_comm, classSize_mul_card_centralizer]

/-! ### 乘积恒等式 -/

theorem classSizeProd_eq [Fintype G] :
    classSizeProd G = ∏ K : ConjClasses G, Nat.card K.carrier := by
  rw [classSizeProd, finprod_eq_prod_of_fintype]

theorem classSizeProd_pos [Finite G] : 0 < classSizeProd G := by
  have := Fintype.ofFinite G
  rw [classSizeProd_eq]
  refine prod_pos fun K _ => ?_
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
  exact classSize_pos x

/-- `∏_x a(x)^{|C_G(x)|} = C(G)^N`。 -/
theorem prod_classSize_pow [Fintype G] :
    ∏ x : G, classSize x ^ Nat.card (Subgroup.centralizer {x}) =
      classSizeProd G ^ Nat.card G := by
  rw [classSizeProd_eq, ← prod_pow, ← prod_fiberwise univ (ConjClasses.mk : G → ConjClasses G)]
  refine prod_congr rfl fun K _ => ?_
  obtain ⟨x₀, rfl⟩ := ConjClasses.mk_surjective K
  rw [prod_congr rfl (g := fun _ => classSize x₀ ^ (Nat.card G / classSize x₀)), prod_const,
    card_fiber, card_carrier_mk, ← pow_mul, Nat.div_mul_cancel (classSize_dvd x₀)]
  intro x hx
  rw [mem_filter] at hx
  rw [card_centralizer_eq, classSize_eq_of_mk_eq hx.2]

/-- Prop 2.2 证明中的恒等式：`∏_{(x,y) ∈ Ω} a(x) a(y) = C(G)^{2N}`。 -/
theorem prod_commPairs [Fintype G] :
    ∏ p ∈ commPairs G, classSize p.1 * classSize p.2 = classSizeProd G ^ (2 * Nat.card G) := by
  rw [prod_mul_distrib, prod_commPairs_fst, prod_commPairs_snd, prod_classSize_pow, ← pow_add,
    two_mul]

/-- `Σ_x 1/a(x) = k`（每个共轭类贡献 `|K| · 1/|K| = 1`）。 -/
theorem sum_inv_classSize [Fintype G] :
    ∑ x : G, ((classSize x : ℝ))⁻¹ = Nat.card (ConjClasses G) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h : ∀ x : G, ((classSize x : ℝ))⁻¹ =
      (Nat.card (Subgroup.centralizer {x}) : ℝ) / Nat.card G := by
    intro x
    have hx : (0 : ℝ) < classSize x := by exact_mod_cast classSize_pos x
    rw [← classSize_mul_card_centralizer x, Nat.cast_mul]
    field_simp
  have hsum : ∑ x : G, Nat.card (Subgroup.centralizer {x}) =
      Nat.card (ConjClasses G) * Nat.card G := by
    have := sum_commPairs_fst (G := G) (fun _ => (1 : ℕ))
    simp only [smul_eq_mul, mul_one] at this
    rw [← card_commPairs, card_eq_sum_ones, this]
  simp_rw [h, ← sum_div]
  rw [← Nat.cast_sum, hsum, Nat.cast_mul]
  field_simp

/-! ### Proposition 2.2 -/

variable (G) in
/-- `M(G) = (1/(Nk)) Σ_{(x,y) ∈ Ω} 1/(a(x) a(y))`。 -/
noncomputable def M [Fintype G] : ℝ :=
  1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) *
    ∑ p ∈ commPairs G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹

theorem card_conjClasses_pos [Finite G] : 0 < Nat.card (ConjClasses G) := Nat.card_pos

theorem inv_classSize_mul_pos [Finite G] (p : G × G) :
    0 < ((classSize p.1 : ℝ) * classSize p.2)⁻¹ :=
  inv_pos.2 (mul_pos (Nat.cast_pos.2 (classSize_pos _)) (Nat.cast_pos.2 (classSize_pos _)))

/-- 把 `Ω` 上的和放大到 `G × G` 上：`Σ_{Ω} 1/(a(x)a(y)) = k²` 减去不交换对的贡献。 -/
theorem sum_univ_inv_classSize_mul [Fintype G] :
    ∑ p : G × G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ = (Nat.card (ConjClasses G) : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type, ← sum_inv_classSize, sq, sum_mul_sum]
  simp only [mul_inv]

theorem sum_commPairs_le [Fintype G] :
    ∑ p ∈ commPairs G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ ≤
      (Nat.card (ConjClasses G) : ℝ) ^ 2 := by
  rw [← sum_univ_inv_classSize_mul]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun p _ _ => (inv_classSize_mul_pos p).le

theorem sum_commPairs_lt [Fintype G] (h : ∃ x y : G, ¬ Commute x y) :
    ∑ p ∈ commPairs G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ <
      (Nat.card (ConjClasses G) : ℝ) ^ 2 := by
  obtain ⟨x, y, hxy⟩ := h
  rw [← sum_univ_inv_classSize_mul]
  exact sum_lt_sum_of_subset (subset_univ _) (mem_univ (x, y)) (by rwa [mem_commPairs])
    (inv_classSize_mul_pos _) fun p _ _ => (inv_classSize_mul_pos p).le

/-- **Proposition 2.2**（右半）：`M(G) ≤ k/N`。 -/
theorem M_le [Fintype G] : M G ≤ Nat.card (ConjClasses G) / Nat.card G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  calc M G ≤ 1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) *
        (Nat.card (ConjClasses G) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left sum_commPairs_le (by positivity)
    _ = _ := by field_simp

/-- **Proposition 2.2**（右半，严格）：`G` 不交换时 `M(G) < k/N`。 -/
theorem M_lt [Fintype G] (h : ∃ x y : G, ¬ Commute x y) :
    M G < Nat.card (ConjClasses G) / Nat.card G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  calc M G < 1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) *
        (Nat.card (ConjClasses G) : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_left (sum_commPairs_lt h) (by positivity)
    _ = _ := by field_simp

/-- 几何平均–算术平均不等式的准备：权重 `1/(Nk)` 之和为 1，几何平均为 `C(G)^{-2/k}`。 -/
theorem weights_sum [Fintype G] :
    ∑ _p ∈ commPairs G, 1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) = 1 := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [sum_const, card_commPairs, nsmul_eq_mul]
  push_cast
  field_simp

theorem geom_mean_eq [Fintype G] :
    ∏ p ∈ commPairs G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ ^
        (1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G))) =
      (classSizeProd G : ℝ) ^ (-(2 : ℝ) / Nat.card (ConjClasses G)) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have hprod : ∏ p ∈ commPairs G, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ =
      ((classSizeProd G : ℝ) ^ (2 * Nat.card G))⁻¹ := by
    rw [prod_inv_distrib]
    congr 1
    exact_mod_cast prod_commPairs
  rw [Real.finsetProd_rpow _ _ fun p _ => (inv_classSize_mul_pos p).le, hprod,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hC.le,
    ← Real.rpow_neg hC.le]
  congr 1
  push_cast
  field_simp

/-- **Proposition 2.2**（左半）：`C(G)^{-2/k} ≤ M(G)`（几何平均不超过算术平均）。 -/
theorem rpow_le_M [Fintype G] :
    (classSizeProd G : ℝ) ^ (-(2 : ℝ) / Nat.card (ConjClasses G)) ≤ M G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [← geom_mean_eq, M, mul_sum]
  exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun _ _ => by positivity) weights_sum
    fun p _ => (inv_classSize_mul_pos p).le

/-- **Proposition 2.2**（左半，严格）：`G` 不交换时 `C(G)^{-2/k} < M(G)`。 -/
theorem rpow_lt_M [Fintype G] (h : ∃ x y : G, ¬ Commute x y) :
    (classSizeProd G : ℝ) ^ (-(2 : ℝ) / Nat.card (ConjClasses G)) < M G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  obtain ⟨x, y, hxy⟩ := h
  have hx : classSize x ≠ 1 := fun h1 => hxy (classSize_eq_one_iff.1 h1 y)
  rw [← geom_mean_eq, M, mul_sum]
  refine (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos _ _ _ (fun _ _ => by positivity)
    weights_sum fun p _ => (inv_classSize_mul_pos p).le).2
    ⟨(1, 1), mem_commPairs.2 (Commute.one_left 1), (1, x), mem_commPairs.2 (Commute.one_left x),
      ?_⟩
  simp only [classSize_one, Nat.cast_one, one_mul, inv_one]
  intro h1
  apply hx
  exact_mod_cast (inv_eq_one.1 h1.symm)

/-- **Proposition 2.2**：`C(G)^{-2/k} ≤ M(G) ≤ k/N`。 -/
theorem prop_2_2 [Fintype G] :
    (classSizeProd G : ℝ) ^ (-(2 : ℝ) / Nat.card (ConjClasses G)) ≤ M G ∧
      M G ≤ Nat.card (ConjClasses G) / Nat.card G :=
  ⟨rpow_le_M, M_le⟩

/-- **Proposition 2.2**（严格性）：`G` 不交换时两个不等式都是严格的。 -/
theorem prop_2_2_strict [Fintype G] (h : ∃ x y : G, ¬ Commute x y) :
    (classSizeProd G : ℝ) ^ (-(2 : ℝ) / Nat.card (ConjClasses G)) < M G ∧
      M G < Nat.card (ConjClasses G) / Nat.card G :=
  ⟨rpow_lt_M h, M_lt h⟩

/-! ### Theorem 1.1（类大小部分，即 Hida–Kiyota 不等式） -/

/-- 交换群中每个共轭类只有一个元素，`C(G) = 1`。 -/
theorem classSizeProd_eq_one [Finite G] (h : ∀ x y : G, Commute x y) : classSizeProd G = 1 := by
  have := Fintype.ofFinite G
  rw [classSizeProd_eq]
  refine prod_eq_one fun K _ => ?_
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
  exact classSize_eq_one_iff.2 (h x)

/-- 交换群中 `k = N`。 -/
theorem card_conjClasses_eq [Finite G] (h : ∀ x y : G, Commute x y) :
    Nat.card (ConjClasses G) = Nat.card G := by
  have := Fintype.ofFinite G
  have h1 : commPairs G = univ := by ext p; simp [mem_commPairs, h]
  have h2 := card_commPairs (G := G)
  rw [h1, card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card] at h2
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm

/-- `N/k ≤ C(G)^{2/k}`（由 Proposition 2.2 两端取倒数）。 -/
theorem div_le_rpow [Finite G] :
    (Nat.card G : ℝ) / Nat.card (ConjClasses G) ≤
      (classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G)) := by
  have := Fintype.ofFinite G
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have h := rpow_le_M.trans (M_le (G := G))
  rw [neg_div, Real.rpow_neg hC.le] at h
  have := inv_anti₀ (by positivity) h
  rwa [inv_inv, inv_div] at this

/-- `G` 不交换时 `N/k < C(G)^{2/k}`。 -/
theorem div_lt_rpow [Finite G] (hG : ∃ x y : G, ¬ Commute x y) :
    (Nat.card G : ℝ) / Nat.card (ConjClasses G) <
      (classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G)) := by
  have := Fintype.ofFinite G
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have h := (rpow_le_M (G := G)).trans_lt (M_lt hG)
  rw [neg_div, Real.rpow_neg hC.le] at h
  have := inv_strictAnti₀ (by positivity) h
  rwa [inv_inv, inv_div] at this

theorem rpow_two_div_rpow [Finite G] :
    ((classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G))) ^
      ((Nat.card (ConjClasses G) : ℝ) / 2) = classSizeProd G := by
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  rw [← Real.rpow_mul hC.le, div_mul_div_comm, mul_comm, div_self (by positivity),
    Real.rpow_one]

theorem rpow_two_div_pow [Finite G] :
    ((classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G))) ^ Nat.card (ConjClasses G) =
      (classSizeProd G : ℝ) ^ 2 := by
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, div_mul_cancel₀ _ hk.ne', Real.rpow_two]

/-- **Theorem 1.1**（类大小部分；Hida–Kiyota 提出的不等式）：
`|G| = N`、共轭类个数为 `k` 的有限群满足 `(N/k)^{k/2} ≤ C(G)`。 -/
theorem theorem_1_1 [Finite G] :
    ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) ≤
      classSizeProd G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [← rpow_two_div_rpow (G := G)]
  exact Real.rpow_le_rpow (by positivity) div_le_rpow (by positivity)

/-- **Theorem 1.1**（类大小部分，严格性）：`G` 不交换时 `(N/k)^{k/2} < C(G)`。 -/
theorem theorem_1_1_lt [Finite G] (hG : ∃ x y : G, ¬ Commute x y) :
    ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) <
      classSizeProd G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [← rpow_two_div_rpow (G := G)]
  exact Real.rpow_lt_rpow (by positivity) (div_lt_rpow hG) (by positivity)

/-- **Theorem 1.1**（类大小部分，等号情形）：`(N/k)^{k/2} = C(G)` 当且仅当 `G` 交换。 -/
theorem theorem_1_1_eq_iff [Finite G] :
    ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) =
      classSizeProd G ↔ ∀ x y : G, Commute x y := by
  constructor
  · intro h
    by_contra hG
    push Not at hG
    exact (theorem_1_1_lt hG).ne h
  · intro h
    have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
    rw [card_conjClasses_eq h, classSizeProd_eq_one h, div_self hN.ne', Real.one_rpow,
      Nat.cast_one]

/-- **Theorem 1.1**（类大小部分）的整数形式：`N^k ≤ k^k · C(G)²`。 -/
theorem pow_le_mul_sq [Finite G] :
    Nat.card G ^ Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) * classSizeProd G ^ 2 := by
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have h := pow_le_pow_left₀ (by positivity) (div_le_rpow (G := G)) (Nat.card (ConjClasses G))
  rw [rpow_two_div_pow, div_pow, div_le_iff₀ (by positivity), mul_comm] at h
  exact_mod_cast h

/-- 整数形式的严格性：`G` 不交换时 `N^k < k^k · C(G)²`。 -/
theorem pow_lt_mul_sq [Finite G] (hG : ∃ x y : G, ¬ Commute x y) :
    Nat.card G ^ Nat.card (ConjClasses G) <
      Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) * classSizeProd G ^ 2 := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have h := pow_lt_pow_left₀ (div_lt_rpow hG) (by positivity)
    (card_conjClasses_pos (G := G)).ne'
  rw [rpow_two_div_pow, div_pow, div_lt_iff₀ (by positivity), mul_comm] at h
  exact_mod_cast h

/-- 整数形式的等号情形：`N^k = k^k · C(G)²` 当且仅当 `G` 交换。 -/
theorem pow_eq_mul_sq_iff [Finite G] :
    Nat.card G ^ Nat.card (ConjClasses G) =
      Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) * classSizeProd G ^ 2 ↔
      ∀ x y : G, Commute x y := by
  constructor
  · intro h
    by_contra hG
    push Not at hG
    exact (pow_lt_mul_sq hG).ne h
  · intro h
    rw [card_conjClasses_eq h, classSizeProd_eq_one h, one_pow, mul_one]

/-- `k = N` 当且仅当 `G` 交换。 -/
theorem card_conjClasses_eq_iff [Finite G] :
    Nat.card (ConjClasses G) = Nat.card G ↔ ∀ x y : G, Commute x y := by
  refine ⟨fun h x y => ?_, card_conjClasses_eq⟩
  have := Fintype.ofFinite G
  have h1 : commPairs G = univ := by
    apply eq_univ_of_card
    rw [card_commPairs, h, Fintype.card_prod, Nat.card_eq_fintype_card]
  have : (x, y) ∈ commPairs G := h1 ▸ mem_univ _
  exact mem_commPairs.1 this

/-! ### Corollary 2.3 -/

variable (G) in
/-- `q(G) = P(U₁U₂ = U₂U₁)`：`U₁`、`U₂` 独立，各自"先均匀选一个共轭类，再在类中均匀选一个元素"。
在这一抽样下有序对 `(x, y)` 的概率是 `1/(k² a(x) a(y))`，所以 `q(G)` 是这些概率在 `Ω` 上的和。 -/
noncomputable def q [Fintype G] : ℝ :=
  ∑ p ∈ commPairs G, ((Nat.card (ConjClasses G) : ℝ) ^ 2 * classSize p.1 * classSize p.2)⁻¹

/-- 上述抽样确实给出 `G × G` 上的概率分布（总和为 1）。 -/
theorem sum_univ_sampling [Fintype G] :
    ∑ p : G × G, ((Nat.card (ConjClasses G) : ℝ) ^ 2 * classSize p.1 * classSize p.2)⁻¹ = 1 := by
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  simp_rw [mul_assoc, mul_inv (((Nat.card (ConjClasses G) : ℕ) : ℝ) ^ 2)]
  rw [← mul_sum, sum_univ_inv_classSize_mul]
  field_simp

theorem q_pos [Fintype G] : 0 < q G := by
  refine sum_pos' (fun p _ => ?_) ⟨(1, 1), mem_commPairs.2 (Commute.one_left 1), ?_⟩
  · have := inv_classSize_mul_pos p
    rw [mul_assoc, mul_inv]
    have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
    positivity
  · simp only [classSize_one, Nat.cast_one, mul_one]
    have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
    positivity

/-- **Corollary 2.3**（第一式）：`M(G) = (k/N) q(G)`。 -/
theorem M_eq_q [Fintype G] : M G = Nat.card (ConjClasses G) / Nat.card G * q G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [M, q, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h1 : (0 : ℝ) < classSize p.1 := by exact_mod_cast classSize_pos p.1
  have h2 : (0 : ℝ) < classSize p.2 := by exact_mod_cast classSize_pos p.2
  field_simp

/-- **Corollary 2.3**（第二式）：`C(G)^{2/k} ≥ N/(k q(G))`。 -/
theorem cor_2_3 [Fintype G] :
    (Nat.card G : ℝ) / (Nat.card (ConjClasses G) * q G) ≤
      (classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G)) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have hq := q_pos (G := G)
  have h := (rpow_le_M (G := G)).trans_eq M_eq_q
  rw [neg_div, Real.rpow_neg hC.le] at h
  have := inv_anti₀ (by positivity) h
  rw [inv_inv] at this
  convert this using 1
  field_simp

/-! ### Proposition 3.2（类大小部分）与 Corollary 3.1（类大小部分） -/

section Prod

variable {A B : Type*} [Group A] [Group B]

theorem isConj_prod {x y : A × B} : IsConj x y ↔ IsConj x.1 y.1 ∧ IsConj x.2 y.2 := by
  simp only [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.1, rfl⟩, ⟨c.2, rfl⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨(c, d), Prod.ext hc hd⟩

/-- `A × B` 的共轭类恰为 `K × L`（`K ∈ Cl(A)`、`L ∈ Cl(B)`）。 -/
noncomputable def conjClassesProdEquiv : ConjClasses (A × B) ≃ ConjClasses A × ConjClasses B :=
  Equiv.ofBijective
    (fun K => (ConjClasses.map (MonoidHom.fst A B) K, ConjClasses.map (MonoidHom.snd A B) K)) (by
    constructor
    · intro K L h
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective L
      have h' : ConjClasses.mk x.1 = ConjClasses.mk y.1 ∧
          ConjClasses.mk x.2 = ConjClasses.mk y.2 := Prod.mk.inj h
      rw [ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_eq_mk_iff_isConj] at h'
      exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_prod.2 h')
    · rintro ⟨K, L⟩
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
      obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective L
      exact ⟨ConjClasses.mk (a, b), rfl⟩)

theorem conjClassesProdEquiv_mk (a : A) (b : B) :
    conjClassesProdEquiv (ConjClasses.mk (a, b)) = (ConjClasses.mk a, ConjClasses.mk b) := rfl

/-- `|(a, b)^{A×B}| = |a^A| · |b^B|`。 -/
theorem classSize_prod (a : A) (b : B) : classSize (a, b) = classSize a * classSize b := by
  have h : (ConjClasses.mk (a, b)).carrier =
      (ConjClasses.mk a).carrier ×ˢ (ConjClasses.mk b).carrier := by
    ext ⟨x, y⟩
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_prod,
      Set.mem_prod]
  rw [classSize, h, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  rfl

/-- `k(A × B) = k(A) k(B)`。 -/
theorem card_conjClasses_prod :
    Nat.card (ConjClasses (A × B)) = Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  rw [Nat.card_congr conjClassesProdEquiv, Nat.card_prod]

/-- **Proposition 3.2**（类大小部分）：`C(A × B) = C(A)^{k(B)} C(B)^{k(A)}`。 -/
theorem classSizeProd_prod [Finite A] [Finite B] :
    classSizeProd (A × B) =
      classSizeProd A ^ Nat.card (ConjClasses B) * classSizeProd B ^ Nat.card (ConjClasses A) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  -- 这里直接展开 `finprod`，让 `Fintype` 实例都在当前语境中合成，避免与 `classSizeProd_eq`
  -- 中（对一般 `G` 用经典 `DecidableEq` 得到的）实例不一致。
  rw [classSizeProd, classSizeProd, classSizeProd, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.prod_equiv conjClassesProdEquiv _
      (fun KL : ConjClasses A × ConjClasses B => Nat.card KL.1.carrier * Nat.card KL.2.carrier)
      fun K => ?_, Fintype.prod_prod_type]
  · simp only [prod_mul_distrib, prod_const, card_univ, ← Nat.card_eq_fintype_card, prod_pow]
  · obtain ⟨⟨a, b⟩, rfl⟩ := ConjClasses.mk_surjective K
    rw [conjClassesProdEquiv_mk]
    exact classSize_prod a b

end Prod

/-- Corollary 3.1 的类大小部分：`p`-群的 `C(P)` 是 `p` 的幂。 -/
theorem classSizeProd_eq_prime_pow {p : ℕ} [hp : Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    ∃ a, classSizeProd G = p ^ a := by
  have := Fintype.ofFinite G
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  have h : ∀ K : ConjClasses G, ∃ m, Nat.card K.carrier = p ^ m := by
    intro K
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
    have hx : classSize x ∣ p ^ n := hn ▸ classSize_dvd x
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 hx
    exact ⟨m, hm⟩
  choose e he using h
  exact ⟨∑ K, e K, by rw [classSizeProd_eq, prod_congr rfl fun K _ => he K, prod_pow_eq_pow_sum]⟩

/-! ### 特征标次数部分（条件形式化）

Mathlib 目前没有有限群不可约复特征标的集合 `Irr(G)`，也没有 `|Irr(G)| = k(G)`、次数平方和公式
`Σ χ(1)² = |G|`、`χ(1) ∣ |G|` 等结论。下面把论文用到的这些事实写成**假设**
`IsDegreeFamily G d`：`d : ι → ℕ` 是一族正整数，`|ι| = k(G)`，`Σ dᵢ² = |G|`，且某个 `dᵢ = 1`。
对真正的不可约特征标次数，这些假设由特征标理论保证（Isaacs, *Character Theory of Finite
Groups*, Ch. 2），但本文件**没有证明**这一点；以下关于 `D(G) = ∏ dᵢ` 的结论都只是在这些假设下
成立的条件定理。 -/

section Degrees

variable {ι : Type*} [Fintype ι]

/-- 次数平方的几何平均不超过算术平均：`(∏ dᵢ²)^{1/n} ≤ (Σ dᵢ²)/n`（`n = |ι| > 0`）。 -/
theorem geom_mean_sq_le (d : ι → ℕ) (hι : 0 < Fintype.card ι) :
    (∏ i, ((d i : ℝ) ^ 2)) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ (∑ i, (d i : ℝ) ^ 2) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun i => (d i : ℝ) ^ 2) (fun _ _ => by positivity) (by simp [card_univ]; field_simp)
    (fun _ _ => by positivity)
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← mul_sum] at h
  rwa [inv_mul_eq_div] at h

theorem geom_mean_sq_lt (d : ι → ℕ) (hι : 0 < Fintype.card ι) (hne : ∃ i j, d i ≠ d j) :
    (∏ i, ((d i : ℝ) ^ 2)) ^ ((Fintype.card ι : ℝ)⁻¹) < (∑ i, (d i : ℝ) ^ 2) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  obtain ⟨i, j, hij⟩ := hne
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos univ
    (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun i => (d i : ℝ) ^ 2) (fun _ _ => by positivity)
    (by simp [card_univ]; field_simp) (fun _ _ => by positivity)).2
    ⟨i, mem_univ _, j, mem_univ _, fun h => hij (Nat.pow_left_injective two_ne_zero
      (by exact_mod_cast h))⟩
  rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← mul_sum] at h
  rwa [inv_mul_eq_div] at h

/-- 整数形式的 AM–GM：`(∏ dᵢ)² · n^n ≤ (Σ dᵢ²)^n`。 -/
theorem prod_sq_mul_pow_le (d : ι → ℕ) :
    (∏ i, d i) ^ 2 * Fintype.card ι ^ Fintype.card ι ≤ (∑ i, d i ^ 2) ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hι
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h := pow_le_pow_left₀ (by positivity) (geom_mean_sq_le d hι) (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (by positivity) hι.ne', div_pow, le_div_iff₀ (by positivity),
    prod_pow] at h
  exact_mod_cast h

theorem prod_sq_mul_pow_lt (d : ι → ℕ) (hne : ∃ i j, d i ≠ d j) :
    (∏ i, d i) ^ 2 * Fintype.card ι ^ Fintype.card ι < (∑ i, d i ^ 2) ^ Fintype.card ι := by
  have hι : 0 < Fintype.card ι := by
    obtain ⟨i, -⟩ := hne
    exact Fintype.card_pos_iff.2 ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h := pow_lt_pow_left₀ (geom_mean_sq_lt d hι hne) (by positivity) hι.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hι.ne', div_pow, lt_div_iff₀ (by positivity),
    prod_pow] at h
  exact_mod_cast h

/-- 论文用到的特征标理论事实（作为假设）：`d` 是 `G` 的不可约复特征标次数（每个特征标一项）。 -/
structure IsDegreeFamily (G : Type*) [Group G] (d : ι → ℕ) : Prop where
  /-- `|Irr(G)| = k(G)`。 -/
  card_eq : Fintype.card ι = Nat.card (ConjClasses G)
  /-- 次数平方和公式 `Σ χ(1)² = |G|`。 -/
  sum_sq : ∑ i, d i ^ 2 = Nat.card G
  /-- 次数都是正整数。 -/
  pos : ∀ i, 0 < d i
  /-- 平凡特征标的次数为 1。 -/
  exists_one : ∃ i, d i = 1

/-- 交换群的次数全为 1：`Σ dᵢ² = N = k = |ι|` 且 `dᵢ ≥ 1`。 -/
theorem IsDegreeFamily.eq_one_of_comm [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d)
    (hG : ∀ x y : G, Commute x y) (i : ι) : d i = 1 := by
  by_contra hi
  have h1 : 1 < d i ^ 2 := by
    have := hd.pos i
    have : 2 ≤ d i := by omega
    nlinarith
  have h2 : ∑ _j : ι, 1 < ∑ j, d j ^ 2 :=
    sum_lt_sum (fun j _ => Nat.one_le_pow _ _ (hd.pos j)) ⟨i, mem_univ _, h1⟩
  rw [hd.sum_sq, sum_const, card_univ, smul_eq_mul, mul_one, hd.card_eq,
    card_conjClasses_eq hG] at h2
  exact lt_irrefl _ h2

/-- 非交换群的次数不全相等（否则全为 1，从而 `N = k`）。 -/
theorem IsDegreeFamily.exists_ne [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d)
    (hG : ∃ x y : G, ¬ Commute x y) : ∃ i j, d i ≠ d j := by
  obtain ⟨i₀, hi₀⟩ := hd.exists_one
  by_contra h
  push Not at h
  have hk : Nat.card (ConjClasses G) = Nat.card G := by
    rw [← hd.card_eq, ← hd.sum_sq, sum_congr rfl fun j _ => by rw [h j i₀, hi₀], sum_const,
      card_univ, smul_eq_mul, one_pow, mul_one]
  obtain ⟨x, y, hxy⟩ := hG
  exact hxy (card_conjClasses_eq_iff.1 hk x y)

/-- **Theorem 1.1**（次数部分，条件形式）：`D(G)² · k^k ≤ N^k`，即 `D(G) ≤ (N/k)^{k/2}`。 -/
theorem degree_le [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    (∏ i, d i) ^ 2 * Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) ≤
      Nat.card G ^ Nat.card (ConjClasses G) := by
  have := prod_sq_mul_pow_le d
  rwa [hd.card_eq, hd.sum_sq] at this

/-- **Theorem 1.1**（次数部分，条件形式，等号情形）：`D(G)² · k^k = N^k` 当且仅当 `G` 交换。 -/
theorem degree_eq_iff [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    (∏ i, d i) ^ 2 * Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) =
      Nat.card G ^ Nat.card (ConjClasses G) ↔ ∀ x y : G, Commute x y := by
  constructor
  · intro h
    by_contra hG
    push Not at hG
    have := prod_sq_mul_pow_lt d (hd.exists_ne hG)
    rw [hd.card_eq, hd.sum_sq] at this
    exact this.ne h
  · intro hG
    rw [prod_congr rfl fun i _ => hd.eq_one_of_comm hG i, prod_const_one, one_pow, one_mul,
      card_conjClasses_eq hG]

/-- **Theorem 1.1**（实数形式，条件）：`D(G) ≤ (N/k)^{k/2} ≤ C(G)`。 -/
theorem theorem_1_1_full [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    ((∏ i, d i : ℕ) : ℝ) ≤
        ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) ∧
      ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) ≤
        classSizeProd G := by
  refine ⟨?_, theorem_1_1⟩
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have h : ((∏ i, d i : ℕ) : ℝ) ^ 2 ≤ ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^
      Nat.card (ConjClasses G) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast degree_le hd
  have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)] at h'
  rw [show ((2 : ℕ) : ℝ) * 2⁻¹ = 1 by norm_num, Real.rpow_one] at h'
  rwa [← div_eq_mul_inv] at h'

/-- `D(G) ≤ C(G)`（条件形式）。 -/
theorem degree_le_classSizeProd [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    ∏ i, d i ≤ classSizeProd G := by
  have h1 := degree_le hd
  have h2 := pow_le_mul_sq (G := G)
  have hk : 0 < Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) :=
    pow_pos card_conjClasses_pos _
  have : (∏ i, d i) ^ 2 ≤ classSizeProd G ^ 2 := by
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_left (h1.trans h2) hk
  exact (Nat.pow_le_pow_iff_left two_ne_zero).1 this

/-- **Theorem 1.1** 的推论（条件形式）：Harada 数 `h(G) = C(G)/D(G) > 1` 当且仅当 `G` 不交换。 -/
theorem degree_lt_classSizeProd_iff [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    ∏ i, d i < classSizeProd G ↔ ∃ x y : G, ¬ Commute x y := by
  constructor
  · intro h
    by_contra hG
    push Not at hG
    rw [prod_congr rfl fun i _ => hd.eq_one_of_comm hG i, prod_const_one,
      classSizeProd_eq_one hG] at h
    exact lt_irrefl _ h
  · intro hG
    have h1 := degree_le hd
    have h2 := pow_lt_mul_sq hG
    have hk : 0 < Nat.card (ConjClasses G) ^ Nat.card (ConjClasses G) :=
      pow_pos card_conjClasses_pos _
    have : (∏ i, d i) ^ 2 < classSizeProd G ^ 2 := by
      rw [mul_comm] at h1
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hk.le
    exact (Nat.pow_lt_pow_iff_left two_ne_zero).1 this

/-- **Corollary 2.3**（第三式，条件形式）：`h(G) ≥ q(G)^{-k/2}`。 -/
theorem cor_2_3_harada [Fintype G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    q G ^ (-(Nat.card (ConjClasses G) : ℝ) / 2) ≤
      (classSizeProd G : ℝ) / ((∏ i, d i : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hq := q_pos (G := G)
  have hD : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun i _ => hd.pos i
  -- `C ≥ (N/(kq))^{k/2} = (N/k)^{k/2} q^{-k/2}`，`D ≤ (N/k)^{k/2}`
  have hC : ((Nat.card G : ℝ) / (Nat.card (ConjClasses G) * q G)) ^
      ((Nat.card (ConjClasses G) : ℝ) / 2) ≤ classSizeProd G := by
    rw [← rpow_two_div_rpow (G := G)]
    exact Real.rpow_le_rpow (by positivity) cor_2_3 (by positivity)
  have hsplit : ((Nat.card G : ℝ) / (Nat.card (ConjClasses G) * q G)) ^
      ((Nat.card (ConjClasses G) : ℝ) / 2) =
      ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^ ((Nat.card (ConjClasses G) : ℝ) / 2) *
        q G ^ (-(Nat.card (ConjClasses G) : ℝ) / 2) := by
    rw [← div_div, Real.div_rpow (by positivity) hq.le, neg_div, Real.rpow_neg hq.le,
      div_eq_mul_inv]
  rw [le_div_iff₀ hD]
  calc q G ^ (-(Nat.card (ConjClasses G) : ℝ) / 2) * ((∏ i, d i : ℕ) : ℝ)
      ≤ q G ^ (-(Nat.card (ConjClasses G) : ℝ) / 2) *
          ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) ^
            ((Nat.card (ConjClasses G) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (theorem_1_1_full hd).1 (by positivity)
    _ = _ := by rw [mul_comm, ← hsplit]
    _ ≤ _ := hC

/-- **Proposition 3.2**（次数部分，纯代数）：若 `A × B` 的次数族是 `(i, j) ↦ dᵢ eⱼ`
（直积的不可约特征标是外张量积，Isaacs Thm 4.21，这里作为前提），则
`D(A × B) = D(A)^{|κ|} D(B)^{|ι|}`。 -/
theorem prod_degree_prod {κ : Type*} [Fintype κ] (d : ι → ℕ) (e : κ → ℕ) :
    ∏ ij : ι × κ, d ij.1 * e ij.2 =
      (∏ i, d i) ^ Fintype.card κ * (∏ j, e j) ^ Fintype.card ι := by
  rw [Fintype.prod_prod_type]
  simp only [prod_mul_distrib, prod_const, card_univ, prod_pow]

/-- **Proposition 3.2**（条件形式）：`h(A × B) = h(A)^{k(B)} h(B)^{k(A)}`。 -/
theorem prop_3_2 {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] {κ : Type*} [Fintype κ]
    {d : ι → ℕ} {e : κ → ℕ} (hd : IsDegreeFamily A d) (he : IsDegreeFamily B e) :
    (classSizeProd (A × B) : ℚ) / ((∏ ij : ι × κ, d ij.1 * e ij.2 : ℕ) : ℚ) =
      ((classSizeProd A : ℚ) / ((∏ i, d i : ℕ) : ℚ)) ^ Nat.card (ConjClasses B) *
        ((classSizeProd B : ℚ) / ((∏ j, e j : ℕ) : ℚ)) ^ Nat.card (ConjClasses A) := by
  rw [classSizeProd_prod, prod_degree_prod, hd.card_eq, he.card_eq]
  push_cast
  rw [div_pow, div_pow, div_mul_div_comm]

/-- **Corollary 3.1**（条件形式）：`P` 是有限 `p`-群，次数都整除 `|P|`，则
`h(P) = p^e`（`e ≥ 0` 为整数），且 `e > 0` 当且仅当 `P` 不交换。 -/
theorem cor_3_1 {p : ℕ} [hp : Fact p.Prime] [Finite G] (hG : IsPGroup p G) {d : ι → ℕ}
    (hd : IsDegreeFamily G d) (hdvd : ∀ i, d i ∣ Nat.card G) :
    ∃ e : ℕ, classSizeProd G = (∏ i, d i) * p ^ e ∧ (0 < e ↔ ∃ x y : G, ¬ Commute x y) := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨a, ha⟩ := classSizeProd_eq_prime_pow hG
  have h : ∀ i, ∃ m, d i = p ^ m := by
    intro i
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (hn ▸ hdvd i)
    exact ⟨m, hm⟩
  choose f hf using h
  have hD : ∏ i, d i = p ^ ∑ i, f i := by rw [prod_congr rfl fun i _ => hf i, prod_pow_eq_pow_sum]
  have hle : ∑ i, f i ≤ a := by
    have := degree_le_classSizeProd hd
    rw [hD, ha] at this
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this
  refine ⟨a - ∑ i, f i, ?_, ?_⟩
  · rw [ha, hD, ← pow_add, Nat.add_sub_cancel' hle]
  · rw [← degree_lt_classSizeProd_iff hd, hD, ha, Nat.pow_lt_pow_iff_right hp.out.one_lt]
    omega

end Degrees

/-! ### Proposition 4.1（熵恒等式） -/

section Entropy

/-- 有限分布的熵 `H = -Σ p log p`（`Real.log 0 = 0`，所以 `0 log 0 = 0` 自动成立）。 -/
noncomputable def entropy {α : Type*} [Fintype α] (P : α → ℝ) : ℝ := -∑ a, P a * Real.log (P a)

variable [Fintype G]

variable (G) in
/-- `Ω` 上的均匀分布 `(X, Y)`。 -/
noncomputable def jointLaw (p : G × G) : ℝ :=
  if Commute p.1 p.2 then 1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) else 0

variable (G) in
/-- `X` 的边缘分布。 -/
noncomputable def lawFst (x : G) : ℝ := ∑ y, jointLaw G (x, y)

variable (G) in
/-- `Y` 的边缘分布。 -/
noncomputable def lawSnd (y : G) : ℝ := ∑ x, jointLaw G (x, y)

variable (G) in
/-- 互信息 `I(X; Y) = H(X) + H(Y) − H(X, Y)`。 -/
noncomputable def mutualInfo : ℝ :=
  entropy (lawFst G) + entropy (lawSnd G) - entropy (jointLaw G)

/-- 式 (3)：`P(X = x) = 1/(k a(x))`。 -/
theorem lawFst_eq (x : G) :
    lawFst G x = 1 / ((Nat.card (ConjClasses G) : ℝ) * classSize x) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have ha : (0 : ℝ) < classSize x := by exact_mod_cast classSize_pos x
  have hc : (classSize x : ℝ) * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
    exact_mod_cast classSize_mul_card_centralizer x
  rw [lawFst]
  simp only [jointLaw]
  rw [← sum_filter, sum_const, card_filter_commute, nsmul_eq_mul, ← hc]
  field_simp

/-- 式 (3)：`P(Y = y) = 1/(k a(y))`。 -/
theorem lawSnd_eq (y : G) :
    lawSnd G y = 1 / ((Nat.card (ConjClasses G) : ℝ) * classSize y) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have ha : (0 : ℝ) < classSize y := by exact_mod_cast classSize_pos y
  have hc : (classSize y : ℝ) * Nat.card (Subgroup.centralizer {y}) = Nat.card G := by
    exact_mod_cast classSize_mul_card_centralizer y
  rw [lawSnd]
  simp only [jointLaw]
  rw [← sum_filter, sum_const, card_filter_commute', nsmul_eq_mul, ← hc]
  field_simp

/-- 按共轭类分组：`Σ_x f(a(x))/a(x) = Σ_K f(|K|)`。 -/
theorem sum_div_classSize (f : ℕ → ℝ) :
    ∑ x : G, f (classSize x) / classSize x = ∑ K : ConjClasses G, f (Nat.card K.carrier) := by
  rw [← sum_fiberwise univ (ConjClasses.mk : G → ConjClasses G)]
  refine sum_congr rfl fun K _ => ?_
  obtain ⟨x₀, rfl⟩ := ConjClasses.mk_surjective K
  have ha : (0 : ℝ) < classSize x₀ := by exact_mod_cast classSize_pos x₀
  rw [sum_congr rfl (g := fun _ => f (classSize x₀) / classSize x₀), sum_const, card_fiber,
    card_carrier_mk, nsmul_eq_mul]
  · field_simp
  · intro x hx
    rw [mem_filter] at hx
    rw [classSize_eq_of_mk_eq hx.2]

theorem log_classSizeProd :
    Real.log (classSizeProd G) = ∑ K : ConjClasses G, Real.log (Nat.card K.carrier) := by
  rw [classSizeProd_eq, Nat.cast_prod, Real.log_prod]
  intro K _
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
  exact_mod_cast (classSize_pos x).ne'

/-- 边缘熵：`H(X) = H(Y) = log k + (1/k) log C(G)`。 -/
theorem entropy_marginal {P : G → ℝ}
    (hP : ∀ x, P x = 1 / ((Nat.card (ConjClasses G) : ℝ) * classSize x)) :
    entropy P = Real.log (Nat.card (ConjClasses G)) +
      Real.log (classSizeProd G) / Nat.card (ConjClasses G) := by
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have h : ∀ x : G, -(P x * Real.log (P x)) =
      (fun n : ℕ => Real.log ((Nat.card (ConjClasses G) : ℝ) * n) /
        Nat.card (ConjClasses G)) (classSize x) / classSize x := by
    intro x
    have ha : (0 : ℝ) < classSize x := by exact_mod_cast classSize_pos x
    rw [hP, one_div, Real.log_inv]
    field_simp
  rw [entropy, ← sum_neg_distrib, sum_congr rfl fun x _ => h x]
  refine (sum_div_classSize (G := G) (fun n : ℕ =>
    Real.log ((Nat.card (ConjClasses G) : ℝ) * n) / Nat.card (ConjClasses G))).trans ?_
  rw [log_classSizeProd, sum_div]
  have h2 : ∀ K : ConjClasses G, Real.log ((Nat.card (ConjClasses G) : ℝ) * Nat.card K.carrier) =
      Real.log (Nat.card (ConjClasses G)) + Real.log (Nat.card K.carrier) := by
    intro K
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
    exact Real.log_mul hk.ne' (by exact_mod_cast (classSize_pos x).ne')
  simp only [h2, sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  field_simp

/-- 联合熵：`H(X, Y) = log(Nk)`。 -/
theorem entropy_jointLaw :
    entropy (jointLaw G) = Real.log ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have h : ∀ p : G × G, jointLaw G p * Real.log (jointLaw G p) =
      if Commute p.1 p.2 then 1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G)) *
        Real.log (1 / ((Nat.card G : ℝ) * Nat.card (ConjClasses G))) else 0 := by
    intro p
    simp only [jointLaw]
    split_ifs <;> simp
  rw [entropy, sum_congr rfl fun p _ => h p, ← sum_filter, sum_const, ← commPairs, card_commPairs,
    nsmul_eq_mul, one_div, Real.log_inv]
  push_cast
  field_simp

/-- **Proposition 4.1**（类大小一侧）：`I(X; Y) = (2/k) log C(G) − log(N/k)`。 -/
theorem mutualInfo_eq :
    mutualInfo G = 2 / Nat.card (ConjClasses G) * Real.log (classSizeProd G) -
      Real.log ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  rw [mutualInfo, entropy_marginal lawFst_eq, entropy_marginal lawSnd_eq, entropy_jointLaw,
    Real.log_mul hN.ne' hk.ne', Real.log_div hN.ne' hk.ne']
  ring

/-- `I(X; Y) = log(C(G)^{2/k} / (N/k)) ≥ 0`，且 `I(X; Y) = 0` 当且仅当 `G` 交换。 -/
theorem mutualInfo_eq_zero_iff : mutualInfo G = 0 ↔ ∀ x y : G, Commute x y := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have hI : mutualInfo G = Real.log ((classSizeProd G : ℝ) ^ ((2 : ℝ) / Nat.card (ConjClasses G)))
      - Real.log ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) := by
    rw [mutualInfo_eq, Real.log_rpow hC]
  constructor
  · intro h
    by_contra hG
    push Not at hG
    have := (Real.log_lt_log_iff (by positivity) (by positivity)).2 (div_lt_rpow hG)
    linarith
  · intro hG
    rw [mutualInfo_eq, classSizeProd_eq_one hG, card_conjClasses_eq hG, div_self hN.ne']
    simp

theorem mutualInfo_nonneg : 0 ≤ mutualInfo G := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  rw [mutualInfo_eq, ← Real.log_rpow hC, sub_nonneg]
  exact Real.log_le_log (by positivity) div_le_rpow

variable {ι : Type*} [Fintype ι]

/-- `D_KL(U ‖ π) = Σ_χ U(χ) log(U(χ)/π(χ))`，`U(χ) = 1/k`，`π(χ) = χ(1)²/N`（Plancherel 测度）。 -/
noncomputable def klDiv (G : Type*) [Group G] (d : ι → ℕ) : ℝ :=
  ∑ i, 1 / (Nat.card (ConjClasses G) : ℝ) *
    Real.log ((1 / (Nat.card (ConjClasses G) : ℝ)) / ((d i : ℝ) ^ 2 / Nat.card G))

omit [Fintype G] in
/-- 条件形式：`D_KL(U ‖ π) = log(N/k) − (2/k) log D(G)`。 -/
theorem klDiv_eq [Finite G] {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    klDiv G d = Real.log ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) -
      2 / Nat.card (ConjClasses G) * Real.log ((∏ i, d i : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hk : (0 : ℝ) < Nat.card (ConjClasses G) := by exact_mod_cast card_conjClasses_pos
  have hd' : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast hd.pos i
  have h : ∀ i, Real.log ((1 / (Nat.card (ConjClasses G) : ℝ)) / ((d i : ℝ) ^ 2 / Nat.card G)) =
      Real.log ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) - 2 * Real.log (d i) := by
    intro i
    have := hd' i
    rw [show (1 / (Nat.card (ConjClasses G) : ℝ)) / ((d i : ℝ) ^ 2 / Nat.card G) =
      ((Nat.card G : ℝ) / Nat.card (ConjClasses G)) / (d i : ℝ) ^ 2 by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [klDiv, sum_congr rfl fun i _ => by rw [h i], ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, hd.card_eq, nsmul_eq_mul, Nat.cast_prod, Real.log_prod fun i _ => (hd' i).ne',
    ← mul_sum]
  field_simp

/-- **Proposition 4.1**（条件形式）：`(2/k) log h(G) = I(X; Y) + D_KL(U ‖ π)`。 -/
theorem prop_4_1 {d : ι → ℕ} (hd : IsDegreeFamily G d) :
    2 / Nat.card (ConjClasses G) *
        Real.log ((classSizeProd G : ℝ) / ((∏ i, d i : ℕ) : ℝ)) =
      mutualInfo G + klDiv G d := by
  have hC : (0 : ℝ) < classSizeProd G := by exact_mod_cast classSizeProd_pos
  have hD : (0 : ℝ) < ((∏ i, d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun i _ => hd.pos i
  rw [mutualInfo_eq, klDiv_eq hd, Real.log_div hC.ne' hD.ne']
  ring

end Entropy

/-! ### §5 的例子：二面体群 `D₈`（Mathlib 的 `DihedralGroup 4`）的类大小一侧 -/

section Example

theorem sum_card_centralizer [Fintype G] :
    ∑ x : G, Nat.card (Subgroup.centralizer {x}) = Nat.card (ConjClasses G) * Nat.card G := by
  have := sum_commPairs_fst (G := G) (fun _ => (1 : ℕ))
  simp only [smul_eq_mul, mul_one] at this
  rw [← card_commPairs, card_eq_sum_ones, this]

theorem card_centralizer_eq_filter [Fintype G] [DecidableEq G] (x : G) :
    Nat.card (Subgroup.centralizer {x}) = #(univ.filter fun y => x * y = y * x) := by
  rw [← card_filter_commute]
  congr 1; ext y; simp [commute_iff_eq]

theorem commPairs_eq_filter [Fintype G] [DecidableEq G] :
    commPairs G = univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1 := by
  ext p; simp [mem_commPairs, commute_iff_eq]

theorem classSize_eq_div [Finite G] (x : G) :
    classSize x = Nat.card G / Nat.card (Subgroup.centralizer {x}) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (classSize_mul_card_centralizer x)

/-- `D₈` 不交换。 -/
theorem dihedral4_not_comm : ∃ x y : DihedralGroup 4, ¬ Commute x y :=
  ⟨.r 1, .sr 0, by rw [commute_iff_eq]; decide⟩

/-- `k(D₈) = 5`。 -/
theorem dihedral4_card_conjClasses : Nat.card (ConjClasses (DihedralGroup 4)) = 5 := by
  have h := sum_card_centralizer (G := DihedralGroup 4)
  simp only [card_centralizer_eq_filter] at h
  have h40 : ∑ x : DihedralGroup 4, #(univ.filter fun y => x * y = y * x) = 40 := by
    decide +kernel
  rw [h40, DihedralGroup.nat_card] at h
  omega

/-- `|Ω| = 40`。 -/
theorem dihedral4_card_commPairs : #(commPairs (DihedralGroup 4)) = 40 := by
  rw [card_commPairs, dihedral4_card_conjClasses, DihedralGroup.nat_card]

/-- `C(D₈) = 8`（三个非中心类各有 2 个元素）。 -/
theorem dihedral4_classSizeProd : classSizeProd (DihedralGroup 4) = 8 := by
  have h := prod_classSize_pow (G := DihedralGroup 4)
  simp only [classSize_eq_div, card_centralizer_eq_filter, DihedralGroup.nat_card] at h
  have h8 : ∏ x : DihedralGroup 4, (2 * 4 / #(univ.filter fun y => x * y = y * x)) ^
      #(univ.filter fun y => x * y = y * x) = 8 ^ 8 := by
    decide +kernel
  rw [h8] at h
  exact (Nat.pow_left_injective (by norm_num : 8 ≠ 0) h).symm

/-- `Σ_{(x,y) ∈ Ω} 1/(a(x) a(y)) = 19`，从而 `M(D₈) = 19/40`、`q(D₈) = 19/25`。 -/
theorem dihedral4_sum : ∑ p ∈ commPairs (DihedralGroup 4),
    ((classSize p.1 : ℝ) * classSize p.2)⁻¹ = 19 := by
  have h : ∀ p : DihedralGroup 4 × DihedralGroup 4, ((classSize p.1 : ℝ) * classSize p.2)⁻¹ =
      (#(univ.filter fun y => p.1 * y = y * p.1) * #(univ.filter fun y => p.2 * y = y * p.2) : ℕ)
        / 64 := by
    intro p
    have h1 := classSize_mul_card_centralizer p.1
    have h2 := classSize_mul_card_centralizer p.2
    rw [card_centralizer_eq_filter, DihedralGroup.nat_card] at h1 h2
    have e1 : (classSize p.1 : ℝ) * #(univ.filter fun y => p.1 * y = y * p.1) = 8 := by
      exact_mod_cast h1
    have e2 : (classSize p.2 : ℝ) * #(univ.filter fun y => p.2 * y = y * p.2) = 8 := by
      exact_mod_cast h2
    have : (classSize p.1 : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos p.1).ne'
    have : (classSize p.2 : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos p.2).ne'
    push_cast
    field_simp
    nlinarith [e1, e2]
  rw [sum_congr rfl fun p _ => h p, ← sum_div, ← Nat.cast_sum, commPairs_eq_filter]
  have hs : ∑ p ∈ univ.filter (fun p : DihedralGroup 4 × DihedralGroup 4 => p.1 * p.2 = p.2 * p.1),
      #(univ.filter fun y => p.1 * y = y * p.1) * #(univ.filter fun y => p.2 * y = y * p.2) =
        1216 := by
    decide +kernel
  rw [hs]
  norm_num

theorem dihedral4_M : M (DihedralGroup 4) = 19 / 40 := by
  rw [M, dihedral4_sum, dihedral4_card_conjClasses, DihedralGroup.nat_card]
  norm_num

theorem dihedral4_q : q (DihedralGroup 4) = 19 / 25 := by
  have h := M_eq_q (G := DihedralGroup 4)
  rw [dihedral4_M, dihedral4_card_conjClasses, DihedralGroup.nat_card] at h
  push_cast at h
  linarith

/-- §5：`8^{-2/5} < 19/40 < 5/8`（Proposition 2.2 对 `D₈` 的数值形式）。 -/
theorem dihedral4_prop_2_2 :
    (8 : ℝ) ^ (-(2 : ℝ) / 5) < 19 / 40 ∧ (19 / 40 : ℝ) < 5 / 8 := by
  have h := prop_2_2_strict dihedral4_not_comm
  rw [dihedral4_M, dihedral4_classSizeProd, dihedral4_card_conjClasses,
    DihedralGroup.nat_card] at h
  push_cast at h
  norm_num at h ⊢
  exact h

end Example

end ClassSizeProduct
