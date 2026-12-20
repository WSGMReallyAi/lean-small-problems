module

public import LeanSmallProblems.CHSH.SpinReduction
public import LeanSmallProblems.CHSH.Operator
public import LeanSmallProblems.CHSH.Balance

/-!
# Weighted monogamy for three-dimensional Clifford directions

The state space is an arbitrary real inner product space. Labels of the
same owner need not commute. Each label has one independently chosen
direction and operator. The final cap theorem has no total-trace hypothesis.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E H I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : E →ₗ[ℝ] EndR H}

structure Clifford (A : E →ₗ[ℝ] EndR H) : Prop where
  sym : ∀ x, (A x).IsSymmetric
  anti : ∀ x y z, A x (A y z) + A y (A x z) = (2 * ⟪x, y⟫) • z

lemma Clifford.exchange (h : Clifford A) (x y : H) (n m : E) :
    ⟪A n x, A m y⟫ + ⟪A m x, A n y⟫ = 2 * ⟪n, m⟫ * ⟪x, y⟫ := by
  rw [h.sym n x, h.sym m x, ← inner_add_right, h.anti, real_inner_smul_right]

lemma Clifford.data (h : Clifford A) : SpinData A := by
  refine ⟨h.sym, fun x n m => ?_⟩
  have e := h.exchange x x n m
  rw [real_inner_comm (A n x) (A m x)] at e
  linarith

lemma Clifford.cross (h : Clifford A) {B C : EndR H}
    (hb : Observable B) (hc : Observable C)
    (ab : ∀ n, Function.Commute (A n) B) (ac : ∀ n, Function.Commute (A n) C)
    (bc : Function.Commute B C) (w : H) : Cross A (B w) (C w) := by
  intro n m
  have e := h.exchange (B w) (C w) n m
  have eq : ⟪A m (B w), A n (C w)⟫ = ⟪A n (B w), A m (C w)⟫ := by
    rw [ab m, ac n, ab n, ac m, hb.symm, bc (A n w), ← hc.symm, real_inner_comm]
  linarith

lemma projected_le (w : H) (L : Submodule ℝ H) [FiniteDimensional ℝ L] (n : E)
    {x : H} (hx : x ∈ L) (hn : ⟪x, x⟫ ≤ 1) :
    ⟪A n w, x⟫ ^ 2 ≤ ⟪proj A w L n, proj A w L n⟫ := by
  rw [real_inner_comm, proj_eq A w L n hx, sq]
  exact (real_inner_mul_inner_self_le _ _).trans
    (mul_le_of_le_one_left real_inner_self_nonneg hn)

variable [Fintype J] [Fintype I] [DecidableEq I]
  (o : J → I) (n : J → E) (μ : J → ℝ)

def block (i : I) : EndR E :=
  ∑ j, if o j = i then μ j • outer (n j) (n j) else 0

def mass (i : I) := ∑ j, if o j = i then μ j else 0

lemma aggregate : ∑ i, block o n μ i = ∑ j, μ j • outer (n j) (n j) := by
  unfold block
  rw [Finset.sum_comm]
  simp

lemma outer_pos (x : E) : (outer x x).IsPositive := by
  rw [isPositive_iff]
  constructor
  · intro y z
    rw [outer_apply, outer_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y, mul_comm]
  intro y
  rw [outer_apply, real_inner_smul_left]
  exact mul_self_nonneg _

variable [FiniteDimensional ℝ E]

lemma feasible (unit : ∀ j, ⟪n j, n j⟫ = 1) (pos : ∀ j, 0 ≤ μ j)
    (bound : ∀ z, ∑ j, μ j * ⟪n j, z⟫ ^ 2 ≤ ‖z‖ ^ 2) :
    block o n μ ∈ slice (mass o μ) := by
  have good (i) : (block o n μ i).IsPositive := by
    apply isPositive_sum
    intro j _
    split
    · exact scale_pos (outer_pos _) (pos j)
    · rw [isPositive_iff]
      exact ⟨fun x y => by simp, fun x => by simp⟩
  refine ⟨good, fun i => ?_, ?_⟩
  · unfold block mass
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rw [map_smul, outer_trace, unit, smul_eq_mul, mul_one]
    · rw [map_zero]
  rw [isPositive_iff]
  constructor
  · intro x y
    rw [slack, LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
      (isPositive_sum _ (fun i _ => good i)).1 x y, id_apply, id_apply]
  intro z
  rw [slack, aggregate, LinearMap.sub_apply, id_apply, inner_sub_left,
    real_inner_self_eq_norm_sq, LinearMap.sum_apply, sum_inner]
  simp only [LinearMap.smul_apply, outer_apply, real_inner_smul_left, ← sq]
  exact sub_nonneg.mpr (bound z)

lemma evaluate (f : I → E →ₗ[ℝ] H) :
    total f (block o n μ) = ∑ j, μ j * ⟪f (o j) (n j), f (o j) (n j)⟫ := by
  rw [total_eq]
  simp only [block, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem (o j) (Finset.mem_univ _) (by
    intro i _ hi
    rw [ite_eq_right (Ne.symm hi), map_zero])]
  rw [ite_eq_left rfl, map_smul, test_outer, smul_eq_mul]

omit [Fintype I] in
/-- The unnormalized total mass may be as large as two. -/
private theorem three_finite [Finite I] (dim : finrank ℝ E = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (pos : ∀ j, 0 ≤ μ j) (bound : ∀ z, ∑ j, μ j * ⟪n j, z⟫ ^ 2 ≤ ‖z‖ ^ 2)
    (per : ∀ i, mass o μ i ≤ 1) (all : ∑ j, μ j ≤ 2)
    (ha : Clifford A) (B : J → EndR H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    ∑ j, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ 1 := by
  let _ := Fintype.ofFinite I
  let s := fun i => (fun j => B j w) '' {j | o j = i}
  let U := fun i => Submodule.span ℝ (s i)
  let _ : ∀ i, FiniteDimensional ℝ (U i) :=
    fun i => FiniteDimensional.span_of_finite ℝ ((Set.toFinite _).image _)
  have cross (i k : I) (ne : i ≠ k) (x : H) (hx : x ∈ U i) (y : H) (hy : y ∈ U k) :
      Cross A x y := by
    apply span_right _ hy
    rintro _ ⟨l, hl, rfl⟩
    apply Cross.symm
    apply span_right _ hx
    rintro _ ⟨j, hj, rfl⟩
    change o j = i at hj
    change o l = k at hl
    exact ha.cross (hb l) (hb j) (ab l) (ab j) (bc l j (by rwa [hj, hl, ne_comm])) w
  have sum : ∑ i, mass o μ i ≤ 2 := by
    unfold mass
    rw [Finset.sum_comm]
    simpa using all
  have h := projection_bound w U dim ha.data hw cross (feasible o n μ unit pos bound) per sum
  rw [evaluate] at h
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pos j)
  exact projected_le w (U (o j)) (n j)
    (Submodule.subset_span (show B j w ∈ s (o j) from ⟨j, rfl, rfl⟩))
    (((hb j).bound w).trans_eq hw)

omit [Fintype I] in
/-- The three-dimensional weighted inequality, with arbitrary receiver type. -/
theorem three (dim : finrank ℝ E = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (pos : ∀ j, 0 ≤ μ j) (bound : ∀ x, ∑ j, μ j * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    (per : ∀ i, mass o μ i ≤ 1) (all : ∑ j, μ j ≤ 2)
    (ha : Clifford A) (B : J → EndR H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    ∑ j, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ 1 := by
  classical
  let r := Set.rangeFactorization o
  let _ : Fintype (Set.range o) := (Set.finite_range o).fintype
  have pm (i : Set.range o) : mass r μ i ≤ 1 := by
    have eq (j : J) : r j = i ↔ o j = i.val := Subtype.ext_iff
    unfold mass
    simp only [eq]
    exact per i
  exact three_finite r n μ dim unit pos bound pm all
    ha B hb ab (fun i j h => bc i j (fun e => h (Subtype.ext e))) w hw

omit [Fintype I] in
/-- Finite tests may use labels from any receiver type. The cap removes
the need for a separate global trace budget. -/
theorem cap (dim : finrank ℝ E = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2)
    (pos : ∀ j, 0 ≤ μ j) (bound : ∀ x, ∑ j, μ j * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    (per : ∀ i, mass o μ i ≤ 1)
    (ha : Clifford A) (B : J → EndR H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    ∑ j, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ 1 := by
  exact three o n μ dim unit pos bound per (Balance.cap_trace μ pos bound hz fit)
    ha B hb ab bc w hw

omit [Fintype I] in
/-- Homogeneous form, including the zero budget. -/
theorem weighted (dim : finrank ℝ E = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {h : ℝ} (hp : 0 ≤ h) (pos : ∀ j, 0 ≤ μ j)
    (bound : ∀ x, ∑ j, μ j * ⟪n j, x⟫ ^ 2 ≤ h * ‖x‖ ^ 2)
    (per : ∀ i, mass o μ i ≤ h) (all : ∑ j, μ j ≤ 2 * h)
    (ha : Clifford A) (B : J → EndR H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    ∑ j, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ h := by
  by_contra! bad
  obtain ⟨d, hd, lt⟩ := exists_between bad
  have dp := hp.trans_lt hd
  have b (x : E) : ∑ j, μ j / d * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_le_iff₀ dp, mul_comm]
    exact (bound x).trans (mul_le_mul_of_nonneg_right hd.le (sq_nonneg _))
  have p (i : I) : mass o (fun j => μ j / d) i ≤ 1 := by
    have eq : mass o (fun j => μ j / d) i = mass o μ i / d := by
      simp only [mass, Finset.sum_div, ite_div, zero_div]
    rw [eq, div_le_iff₀ dp, one_mul]
    exact (per i).trans hd.le
  have t : ∑ j, μ j / d ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ dp]
    linarith
  have le := three o n (fun j => μ j / d) dim unit (fun j => div_nonneg (pos j) dp.le)
    b p t ha B hb ab bc w hw
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_le_iff₀ dp, one_mul] at le
  exact lt.not_ge le

omit [Fintype I] [Fintype J] in
/-- Arbitrary label and receiver sets. Budgets are tested on finite subsets,
so no summability or countability assumption is implicit in the hypotheses. -/
theorem weighted_tsum (dim : finrank ℝ E = 3) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {h : ℝ} (hp : 0 ≤ h) (pos : ∀ j, 0 ≤ μ j)
    (bound : ∀ (s : Finset J) x, ∑ j ∈ s, μ j * ⟪n j, x⟫ ^ 2 ≤ h * ‖x‖ ^ 2)
    (per : ∀ (s : Finset J) i, (∑ j ∈ s, if o j = i then μ j else 0) ≤ h)
    (all : ∀ s : Finset J, ∑ j ∈ s, μ j ≤ 2 * h)
    (ha : Clifford A) (B : J → EndR H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    Summable (fun j => μ j * ⟪A (n j) w, B j w⟫ ^ 2) ∧
      ∑' j, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ h := by
  have nn : 0 ≤ fun j => μ j * ⟪A (n j) w, B j w⟫ ^ 2 :=
    fun j => mul_nonneg (pos j) (sq_nonneg _)
  have le (s : Finset J) : ∑ j ∈ s, μ j * ⟪A (n j) w, B j w⟫ ^ 2 ≤ h := by
    rw [← Finset.sum_coe_sort]
    apply weighted (fun j : s => o j) (fun j => n j) (fun j => μ j) dim
      (fun j => unit j) hp (fun j => pos j) _ _ _ ha (fun j => B j)
      (fun j => hb j) (fun j => ab j) (fun i j => bc i j) w hw
    · intro x
      exact (Finset.sum_coe_sort s (fun j => μ j * ⟪n j, x⟫ ^ 2)).trans_le (bound s x)
    · intro i
      exact (Finset.sum_coe_sort s (fun j => if o j = i then μ j else 0)).trans_le (per s i)
    · exact (Finset.sum_coe_sort s μ).trans_le (all s)
  exact ⟨summable_of_sum_le nn le, Real.tsum_le_of_sum_le nn le⟩

end CHSH.Quantum.Rank
