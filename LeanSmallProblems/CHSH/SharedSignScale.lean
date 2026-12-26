module
public import LeanSmallProblems.CHSH.SharedSignCoherence

/-! # A dimension-free lower bound retaining both scales of the quantum loss -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

/-- d = H / N, u = 1 - Ns. -/
def cap (d u : ℝ) : ℝ := 2 * d + 4 * u

def floor (d u : ℝ) : ℝ :=
  max 0 ((max 0 (d * (1 - u) - √(5 * u * cap d u))) ^ 2 - 3 * u * (u + cap d u))

theorem budget {a b j c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j) (hc : 0 ≤ c)
    (hu : a + b + j ≤ u) : √(b * c) + 2 * √(j * c) ≤ √(5 * u * c) := by
  apply Real.le_sqrt_of_sq_le
  have hb' := Real.sq_sqrt (mul_nonneg hb hc)
  have hj' := Real.sq_sqrt (mul_nonneg hj hc)
  have h := mul_le_mul_of_nonneg_right (show b + j ≤ u by linarith) hc
  linarith only [hb', hj', h, sq_nonneg (2 * √(b * c) - √(j * c))]

theorem cap_bound {a b j c d u t : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hc : 0 ≤ c)
    (hu : a + b + j ≤ u) (h : a + b + d * (1 - u) = c + 2 * t)
    (ht : t ^ 2 ≤ j * c) : c ≤ cap d u := by
  have hu' : 0 ≤ u := by linarith
  have ht' : -t ≤ √(j * c) := Real.le_sqrt_of_sq_le (by rw [neg_sq]; exact ht)
  have hh : 2 * √(j * c) ≤ c / 2 + 2 * j := by
    rw [Real.sqrt_mul hj]
    linarith only [sq_nonneg (√c - 2 * √j), Real.sq_sqrt hc, Real.sq_sqrt hj]
  unfold cap
  linarith only [ha, hb, hu, h, ht', hh, mul_nonneg hd hu']

theorem floor_bound {a b j c d u t z w : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hj : 0 ≤ j) (hc : 0 ≤ c) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hu : a + b + j ≤ u) (h : a + b + d * (1 - u) = c + 2 * t)
    (ht : t ^ 2 ≤ j * c) (hs : c ≤ √(z * a) + √(b * c))
    (hv : z * (1 + w) ≤ w + 3 * (b + c)) :
    floor d u * (1 + w) ≤ a * w := by
  have hu' : 0 ≤ u := by linarith
  have hh := cap_bound hd ha hb hj hc hu h ht
  have hl := (budget ha hb hj hc hu).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5 * u)))
  have hk : max 0 (d * (1 - u) - √(5 * u * cap d u)) ≤ √(z * a) := by
    apply max_le (Real.sqrt_nonneg _)
    linarith only [ha, hb, h, hs, hl, Real.le_sqrt_of_sq_le ht]
  have hk' := pow_le_pow_left₀ (le_max_left _ _) hk 2
  rw [Real.sq_sqrt (mul_nonneg hz ha)] at hk'
  unfold floor
  rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ 1 + w)]
  apply max_le
  · rw [zero_mul]; positivity
  have hu1 : a * (b + c) ≤ u * (u + cap d u) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hu'
  have hu2 : 0 ≤ u * (u + cap d u) * w :=
    mul_nonneg (mul_nonneg hu' (by linarith)) hw
  have hsw := mul_le_mul_of_nonneg_left hv ha
  linarith only [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 1 + w), hsw, hu1, hu2]

theorem combined_scales {u a w z p : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hp : 1 < p)
    (hu : w ≤ (p - 1) * (u - a)) (hv : z * (1 + w) ≤ a * w) :
    z + 2 * √(z / (p - 1)) ≤ u := by
  have hp' : 0 < p - 1 := by linarith
  have huv : 0 ≤ u - a := nonneg_of_mul_nonneg_right (hw.trans hu) hp'
  rcases eq_or_lt_of_le hw with hw0|hw1
  · subst w
    have : z = 0 := by linarith
    rw [this, zero_div, Real.sqrt_zero]
    linarith
  have hza : 0 ≤ a - z := nonneg_of_mul_nonneg_right (by linarith) hw1
  have h : z / (p - 1) ≤ (u - a) * (a - z) := by
    rw [div_le_iff₀ hp']
    linarith only [hv, mul_le_mul_of_nonneg_right hu hza]
  have h' : √(z / (p - 1)) ≤ (u - z) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, h.trans (by linarith only [sq_nonneg (u - a - (a - z))])⟩
  linarith

open scoped RealInnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype I] [Fintype J]
namespace Pair

variable (A : Pair I J H) (v : H)

def read (C : Event H) : ℝ := ⟪(2 : ℝ) • C.op v - v, A.diff v⟫

def mismatch (C : Event H) : ℝ := ‖C.op v - A.a.group.op v‖ ^ 2

theorem read_group :
    A.read v A.a.group = ‖A.diff v‖ ^ 2 := by
  unfold read
  rw [← A.grouped_inner v, A.otherGroup, A.otherFirst, diff]
  simp only [Event.neg_apply, inner_add_right, inner_sub_right, inner_sub_left,
    real_inner_smul_left, A.a.group.left, A.a.group.right, real_inner_self_eq_norm_sq]
  ring

theorem center_shift (C : Event H) :
    A.read v C = ‖A.diff v‖ ^ 2 + 2 * ⟪C.op v - A.a.group.op v, A.diff v⟫ := by
  have h := A.read_group v
  unfold read at h ⊢
  simp only [inner_sub_left, real_inner_smul_left] at h ⊢
  linarith

/-- The assumptions on top of the PVM model are precisely three aggregate
constraints from the deletion argument: score, group errors and false clicks. -/
theorem two_scale_loss (C : Event H) {d u p : ℝ} (hv : ‖v‖ ^ 2 = 1)
    (hd : 0 ≤ d) (hp : 1 < p)
    (heq : A.read v C = A.U v + A.L v + d * (1 - u))
    (hbudget : A.U v + A.L v + A.mismatch v C ≤ u)
    (hcross : A.V v ≤ (p - 1) * (u - (A.U v + A.L v))) :
    floor d u + 2 * √(floor d u / (p - 1)) ≤ u := by
  have hl := A.L_nonneg v
  have ha := A.U_nonneg v
  have hj : 0 ≤ A.mismatch v C := sq_nonneg _
  have ht := real_inner_mul_inner_self_le (C.op v - A.a.group.op v) (A.diff v)
  rw [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at ht
  have h := floor_bound hd ha hl hj (sq_nonneg _) (A.Z_nonneg v) (A.V_nonneg v)
    hbudget (heq.symm.trans (A.center_shift v C)) ht (A.split_estimate v) (A.dephasing v hv)
  apply combined_scales ha (A.V_nonneg v) (le_max_left _ _) hp _ h
  exact hcross.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

end Pair

end CHSH.Quantum.Shared.SignQuantum
