module

public import LeanSmallProblems.CHSH.SpinUniform

/-!
# Quantitative witnesses for single-receiver approximation

The doubled mixture forces a nearly covering cap. Separately, a normalized
four-axis perturbation with a nonzero mixed term has an explicit gap.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Spin

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : J → E}

/-- A physical doubled table forces an error at least (1-2p²)²/6
when the best absolute projection floor p is below the cap threshold. -/
theorem cap_witness (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {x : E} {p : ℝ} (hx : ‖x‖ ≤ 1) (hp : 0 ≤ p) (lo : p ^ 2 < 1 / 2)
    (low : ∀ j, p ≤ |⟪n j, x⟫|)
    (opt : ∀ (y : E) (q : ℝ), ‖y‖ ≤ 1 → 0 ≤ q → q ≤ 1 →
      (∀ j, q ≤ |⟪n j, y⟫|) → q ≤ p) :
    ∃ t, Spin.Feasible.{0} Prod.fst (fun j : Bool × J => n j.2) t ∧
      ∀ δ : ℝ, 0 ≤ δ → Near δ Prod.fst (fun j : Bool × J => n j.2) t →
        (1 - 2 * p ^ 2) ^ 2 ≤ 6 * δ := by
  have hp' : p ≤ 1 := by nlinarith
  let a := 2 * p ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; linarith
  let b := √(1 - a ^ 2 + (a * p) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have eq : b ^ 2 = 1 - a ^ 2 + (a * p) ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (a * p)])
  have hb' : b ≤ 1 := by
    nlinarith only [eq, hb, mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - p ^ 2 by linarith)]
  let r := a • x
  have norm : ‖r‖ ≤ a := by
    rw [show r = a • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hx
  have lower (j : J) : a * p ≤ |⟪n j, r⟫| := by
    unfold r
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (low j) ha
  let w := fun k : Bool => fun j : Bool × J => if j.1 = k then b else a * p
  have ok (k : Bool) : Spin.Feasible.{0} Prod.fst (fun j : Bool × J => n j.2) (w k) := by
    apply Spin.Single.feasible
    apply realize (fun j => unit j.2)
    apply (Cap.fits_iff _ _ _).mpr
    refine ⟨↑k, r, norm.trans ha', fun j e => ?_, fun j ne => ?_⟩
    · have lhs := pow_le_pow_left₀ (mul_nonneg ha hp) (lower j.2) 2
      rw [sq_abs] at lhs
      rw [show w k j = b from ite_eq_left (OnePoint.coe_injective e).symm]
      linarith only [eq, lhs, pow_le_pow_left₀ (norm_nonneg _) norm 2]
    rw [show w k j = a * p from ite_eq_right (fun g => ne (congrArg OnePoint.some g.symm)),
      abs_of_nonneg (mul_nonneg ha hp)]
    exact lower _
  refine ⟨_, midpoint (ok true) (ok false), ?_⟩
  rintro δ hd ⟨_, ⟨K, g, sp, s, one, rfl⟩, err⟩
  obtain ⟨k, y, hy, _, pass⟩ := (Cap.fits_iff _ _ _).mp
    (s.toFits (n := fun j : Bool × J => n j.2) one (fun j => unit j.2))
  have other : ∃ i : Bool, k ≠ ↑i := by
    by_cases g : k = ↑true
    · exact ⟨false, by simp [g]⟩
    exact ⟨true, g⟩
  obtain ⟨i, ne⟩ := other
  have ub := mul_le_of_le_one_right ha hp'
  have hq : (b + a * p) / 2 - δ ≤ p := by
    apply le_trans (le_max_left _ 0)
    apply opt y _ hy (le_max_right _ _) (max_le (by linarith) zero_le_one)
    intro j
    have he : w true (i, j) + w false (i, j) = b + a * p := by
      simp only [w]
      split <;> simp_all [add_comm]
    have h := (cut_le (err (i, j))).trans (pass (i, j) ne)
    simp only [he] at h
    exact le_trans (max_le_max (sub_le_sub (le_abs_self _) le_rfl) le_rfl) h
  have e : (1 - 2 * p ^ 2) ^ 2 = (b - (2 * p - a * p)) * (b + (2 * p - a * p)) := by
    rw [mul_comm (b - _), ← sq_sub_sq, eq]
    unfold a
    ring
  rw [e]
  have hu : 0 ≤ 2 * p - a * p := by nlinarith
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : b - (2 * p - a * p) ≤ 2 * δ)
    (add_nonneg hb hu)) ?_
  nlinarith only [mul_le_mul_of_nonneg_left
    (show b + (2 * p - a * p) ≤ 3 by nlinarith) hd]

theorem cap_stability (unit : ∀ j, ⟪n j, n j⟫ = 1) {δ : ℝ} (hd : 0 ≤ δ)
    (all : ∀ t, Spin.Feasible.{0} Prod.fst (fun j : Bool × J => n j.2) t →
      Near δ Prod.fst (fun j : Bool × J => n j.2) t) :
    ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ j, 1 ≤ 2 * ⟪n j, z⟫ ^ 2 + √(6 * δ) := by
  obtain ⟨z, p, hz, hp, _, low, opt⟩ := best n
  refine ⟨z, hz, fun j => ?_⟩
  have hj := pow_le_pow_left₀ hp (low j) 2
  rw [sq_abs] at hj
  by_cases lo : p ^ 2 < 1 / 2
  · obtain ⟨t, yes, gap⟩ := cap_witness unit hz hp lo low opt
    have h := Real.sqrt_le_sqrt (gap δ hd (all t yes))
    rw [Real.sqrt_sq (show 0 ≤ 1 - 2 * p ^ 2 by linarith)] at h
    linarith
  linarith [Real.sqrt_nonneg (6 * δ)]

/-- The scalar optimization after inserting the two-parameter trial state.
V is the volume of the four original columns. -/
theorem tilt_gap {β V h R m L δ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (vol : V ^ 2 ≤ 1)
    (hr : 0 < R) (hr' : R ≤ 4 * β) (hh : h * R ≤ 1)
    (hm : 0 < m) (hd : 0 ≤ δ) (mixed : m * (β ^ 2 * V ^ 2 / 64) ≤ R * L ^ 2)
    (bound : ∀ t s : ℝ, 2 * t * s * L ≤
      h * t ^ 4 + m * s ^ 2 * (1 + h * t ^ 2) + 4 * δ * (1 + h * t ^ 2)) :
    β ^ 3 * V ^ 4 ≤ 2 ^ 21 * δ := by
  let y := β * V ^ 2 / 1024
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := by
    unfold y
    linarith only [mul_le_of_le_one_left (sq_nonneg V) hβ', vol]
  let t := √(R * y)
  let s := t * L / (2 * m)
  have ht : t ^ 2 = R * y := Real.sq_sqrt (by positivity)
  have hh' : 1 + h * t ^ 2 ≤ 2 := by
    rw [ht, ← mul_assoc]
    linarith only [mul_le_of_le_one_left hy hh, hy']
  have ha : h * t ^ 4 ≤ 4 * β * y ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht, mul_pow]
    have h1 := (mul_le_of_le_one_left hr.le hh).trans hr'
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]
  have eq : 2 * t * s * L = 4 * (m * s ^ 2) := by
    unfold s
    field_simp
    ring
  have lower : y * (β ^ 2 * V ^ 2 / 64) ≤ 4 * (m * s ^ 2) := by
    rw [← eq]
    apply le_of_mul_le_mul_left _ hm
    have f : m * (2 * t * s * L) = t ^ 2 * L ^ 2 := by
      unfold s
      field_simp
    rw [f, ht]
    linarith only [mul_le_mul_of_nonneg_left mixed hy]
  have b := bound t s
  rw [eq] at b
  have hi := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ m * s ^ 2)
  have hi' := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 4 * δ)
  unfold y at ha lower
  linarith only [b, hi, hi', ha, lower]

theorem width_gap {r β V δ : ℝ} (hr : 0 ≤ r) (hb : r ^ 2 / 64 ≤ β)
    (hv : r ^ 3 ≤ V) (h : β ^ 3 * V ^ 4 ≤ 2 ^ 21 * δ) :
    r ^ 18 ≤ 2 ^ 39 * δ := by
  have h1 := pow_le_pow_left₀ (by positivity) hb 3
  have h2 := pow_le_pow_left₀ (by positivity) hv 4
  have hβ : 0 ≤ β := le_trans (by positivity) hb
  linarith only [h, mul_le_mul h1 h2 (by positivity) (by positivity)]

end CHSH.Quantum.Error
