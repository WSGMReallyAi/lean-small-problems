module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose

/-! # Exact count and nonsingularity in the paired leading system -/
@[expose] public section
noncomputable section
namespace RotationPairs

variable {ι : Type*} [Fintype ι]

structure Data (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  hp : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  a : ℝ
  ha : 0 ≤ a
  small : a < 1
  m : ℝ
  hm : 0 < m

def val (i : Fin 3) : ℝ := (i.val : ℝ) - 1

theorem trit (i : Fin 3) : val i = -1 ∨ val i = 0 ∨ val i = 1 := by
  fin_cases i <;> norm_num [val]

variable (D : Data ι)

def mass (x : ι → ℝ) : ℝ := ∑ i, D.p i * x i ^ 2
def level (x : ι → ℝ) : ℝ := D.m + D.a * mass D x
def Root (x : ι → ℝ) : Prop := ∀ i, x i * (x i ^ 2 - level D x) = 0

theorem level_pos (x : ι → ℝ) : 0 < level D x := by
  exact add_pos_of_pos_of_nonneg D.hm (mul_nonneg D.ha
    (Finset.sum_nonneg fun i _ => mul_nonneg (D.hp i) (sq_nonneg _)))

def den (u : ι → Fin 3) := 1 - D.a * mass D (val ∘ u)
def branch (u : ι → Fin 3) (i : ι) := val (u i) * √(D.m / den D u)

theorem den_pos (u : ι → Fin 3) : 0 < den D u := by
  have h : mass D (val ∘ u) ≤ 1 := by
    apply le_trans _ D.total.le
    apply Finset.sum_le_sum
    intro i _
    have h := D.hp i
    change D.p i * val (u i) ^ 2 ≤ D.p i
    rcases trit (u i) with h' | h' | h' <;> rw [h'] <;> nlinarith
  unfold den
  nlinarith [mul_le_mul_of_nonneg_left h D.ha, D.small]

theorem rescale (u : ι → Fin 3) (c : ℝ) :
    mass D (fun i => val (u i) * c) = mass D (val ∘ u) * c ^ 2 := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  ring

theorem branch_level (u : ι → Fin 3) : level D (branch D u) = D.m / den D u := by
  unfold level branch
  rw [rescale, Real.sq_sqrt (div_pos D.hm (den_pos D u)).le]
  have h := div_mul_cancel₀ D.m (den_pos D u).ne'
  rw [show den D u = 1 - D.a * mass D (val ∘ u) from rfl] at *
  linarith

theorem branch_root (u : ι → Fin 3) : Root D (branch D u) := by
  intro i
  rw [branch_level]
  unfold branch
  rw [mul_pow, Real.sq_sqrt (div_pos D.hm (den_pos D u)).le]
  rcases trit (u i) with h | h | h <;> rw [h] <;> ring

theorem complete {x : ι → ℝ} (hx : Root D x) : ∃ u, branch D u = x := by
  have h : ∀ i, ∃ b : Fin 3, x i = val b * √(level D x) := by
    intro i
    rcases mul_eq_zero.mp (hx i) with he | he
    · exact ⟨1, by norm_num [he, val]⟩
    have hsq : x i ^ 2 = √(level D x) ^ 2 := by
      rw [Real.sq_sqrt (level_pos D x).le, sub_eq_zero.mp he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ht | ht
    · exact ⟨2, by norm_num [val]; linarith⟩
    · exact ⟨0, by norm_num [val]; linarith⟩
  choose u hu using h
  have hm : mass D x = mass D (val ∘ u) * level D x := by
    have h' := rescale D u √(level D x)
    rw [← funext hu, Real.sq_sqrt (level_pos D x).le] at h'
    exact h'
  have he : D.m / den D u = level D x := by
    apply (div_eq_iff (den_pos D u).ne').mpr
    unfold den
    have h' : level D x = D.m + D.a * mass D x := rfl
    rw [hm] at h'
    linarith
  refine ⟨u, funext fun i => ?_⟩
  rw [branch, he, ← hu]

theorem count : Nat.card {x // Root D x} = 3 ^ Fintype.card ι := by
  classical
  let g := fun u => (⟨branch D u, branch_root D u⟩ : {x // Root D x})
  have hg : Function.Bijective g := by
    constructor
    · intro u v huv
      have h : branch D u = branch D v := congrArg Subtype.val huv
      have he : D.m / den D u = D.m / den D v := by rw [← branch_level, h, branch_level]
      funext i
      have hv := congrFun h i
      rw [branch, branch, he] at hv
      have hval := mul_right_cancel₀ (Real.sqrt_pos_of_pos (div_pos D.hm (den_pos D v))).ne' hv
      unfold val at hval
      apply Fin.ext
      exact_mod_cast (sub_left_inj.mp hval)
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu⟩ := complete D hx
      exact ⟨u, Subtype.ext hu⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- Every root is regular: the linearized equations force the weighted
radial component to vanish, and then every coordinate vanishes. -/
theorem nonsingular {x : ι → ℝ} (hx : Root D x) (v : ι → ℝ)
    (hv : ∀ i, (3 * x i ^ 2 - level D x) * v i =
      2 * D.a * x i * (∑ j, D.p j * x j * v j)) : v = 0 := by
  let z := ∑ j, D.p j * x j * v j
  have hl := level_pos D x
  have he (i : ι) : level D x * v i = D.a * x i * z := by
    have h : (3 * x i ^ 2 - level D x) * v i = 2 * D.a * x i * z := hv i
    rcases mul_eq_zero.mp (hx i) with ht | ht
    · rw [ht] at h ⊢
      linarith
    rw [sub_eq_zero.mp ht] at h
    linarith
  have hz : level D x * z = D.a * mass D x * z := by
    change level D x * (∑ j, D.p j * x j * v j) = _
    unfold mass
    rw [Finset.mul_sum, Finset.mul_sum _ _ D.a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination D.p i * x i * he i
  have hz0 : z = 0 := by
    unfold level at hz
    exact (mul_eq_zero.mp (show D.m * z = 0 by linarith)).resolve_left D.hm.ne'
  funext i
  apply (mul_eq_zero.mp (show level D x * v i = 0 by rw [he, hz0, mul_zero])).resolve_left hl.ne'

end RotationPairs
