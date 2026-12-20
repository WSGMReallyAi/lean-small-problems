module
public import LeanSmallProblems.BlackHoles.RotationSystem

/-!
# Unequal charges of total active weight at most one quarter

The index set here contains only the nonzero fields. The omitted zero fields
have D = 1 and do not couple to the dragging equation.
-/

@[expose] public section
noncomputable section
namespace SlowRotation
namespace Sparse
open Finset Set

variable {ι : Type*} [Fintype ι] {p q e : ι → ℝ} {h t : ℝ}

private theorem covariance (p x y : ι → ℝ) :
    (∑ i, ∑ j, p i * p j * ((x i - x j) * (y i - y j))) =
    2 * ((∑ i, p i) * (∑ i, p i * (x i * y i)) -
      (∑ i, p i * x i) * (∑ i, p i * y i)) := by
  have alg (a b c d : ℝ) : 2 * (a * b - c * d) = a*b + b*a - c*d - d*c := by ring
  rw [alg]
  simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def mean (p q : ι → ℝ) (t : ℝ) := ∑ i, p i * (q i / (1 + q i * t))

theorem sparse_bound [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hh : 0 < h) (ht : 0 < t) (hs : 4 * ∑ i, p i ≤ 1)
    (hne : 4 * ∑ i, p i < 1 ∨ ∃ i j, q i ≠ q j) :
    4 * (∑ i, p i * (q i / (h + q i))) * mean p q t <
      ∑ i, p i * (q i / (h + q i) * (q i / (1 + q i * t))) := by
  let x := fun i => q i / (h + q i)
  let y := fun i => q i / (1 + q i * t)
  let z := fun i j => p i * p j * ((x i - x j) * (y i - y j))
  have hz (i j : ι) : z i j = p i * p j * h * (q i - q j)^2 /
      ((h + q i) * (h + q j) * (1 + q i * t) * (1 + q j * t)) := by
    have := hq i
    have := hq j
    unfold z x y
    field_simp
    ring
  have hn (i j : ι) : 0 ≤ z i j := by
    rw [hz]; have := hp i; have := hp j; have := hq i; have := hq j; positivity
  have hd : 0 < ∑ i, p i * (x i * y i) := by
    apply sum_pos _ univ_nonempty
    intro i _
    unfold x y
    have := hq i; have := hp i; positivity
  have hc := covariance p x y
  change (∑ i, ∑ j, z i j) = _ at hc
  change 4 * (∑ i, p i * x i) * (∑ i, p i * y i) < ∑ i, p i * (x i * y i)
  rcases hne with hlt | ⟨i, j, hij⟩
  · have hn' : 0 ≤ ∑ i, ∑ j, z i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hn i j
    linarith only [hc, hn', mul_lt_mul_of_pos_right hlt hd]
  · have hz' : 0 < z i j := by
      rw [hz]; have := hp i; have := hp j; have := hq i; have := hq j
      have := sub_ne_zero.mpr hij
      positivity
    have hn' : 0 < ∑ i, ∑ j, z i j := sum_pos'
      (fun a _ => sum_nonneg fun b _ => hn a b)
      ⟨i, mem_univ _, sum_pos' (fun b _ => hn i b) ⟨j, mem_univ _, hz'⟩⟩
    linarith only [hc, hn', mul_le_mul_of_nonneg_right hs hd.le]

/-- Reciprocal of the product C, written using logarithms. -/
def factor (p q : ι → ℝ) (t : ℝ) :=
  Real.exp (∑ i, -4 * p i * Real.log (1 + q i * t))
def wt (p q : ι → ℝ) (t : ℝ) := t^2 * factor p q t
def pot (p q : ι → ℝ) (i : ι) (t : ℝ) := (1 + q i * t)^2 * factor p q t
def kin (p q : ι → ℝ) (h : ℝ) (i : ι) (t : ℝ) := t^2 * (1 - h*t) * pot p q i t
def source (p q e : ι → ℝ) (i : ι) (t : ℝ) := 6 * wt p q t * e i
def trial (q e : ι → ℝ) (h : ℝ) (i : ι) (t : ℝ) :=
  2 * e i * t / ((h + q i) * (1 + q i * t))
def trialFlux (p q e : ι → ℝ) (h : ℝ) (i : ι) (t : ℝ) :=
  2 * e i / (h + q i) * t^2 * (1 - h*t) * factor p q t
def residual (p q e : ι → ℝ) (h : ℝ) (i : ι) (t : ℝ) :=
  2 * e i / (h + q i) * wt p q t * (-q i + 4 * (1 + q i*t) * mean p q t)
def refDrag (p q : ι → ℝ) (t : ℝ) := 2 * t^3 * factor p q t

theorem factor_deriv (p : ι → ℝ) (hq : ∀ i, 0 < q i) (ht : 0 ≤ t) :
    HasDerivAt (factor p q) (-4 * mean p q t * factor p q t) t := by
  have hd (i : ι) := ((((hasDerivAt_id' t).const_mul (q i)).const_add 1).log
    (by have := hq i; positivity)).const_mul (-4 * p i)
  convert (HasDerivAt.fun_sum (u := univ) fun i _ => hd i).exp using 1
  · rfl
  unfold mean factor
  rw [mul_sum, mul_comm (Real.exp _)]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem trial_mean (p : ι → ℝ) (hq : ∀ i, 0 < q i) (hh : 0 < h) (ht : 0 ≤ t)
    (he : ∀ i, e i ^ 2 = q i * (h + q i)) :
    chargeSum p e (trial q e h) t = 2 * t * mean p q t := by
  unfold chargeSum trial mean
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have := hq i
  field_simp
  ring_nf
  rw [he]
  ring

theorem trial_solution (p : ι → ℝ) (hq : ∀ i, 0 < q i) (hh : 0 < h)
    (he : ∀ i, e i ^ 2 = q i * (h + q i)) :
    Forced h⁻¹ p e (kin p q h) (pot p q) (wt p q) (trial q e h) (trialFlux p q e h)
      (source p q e + residual p q e h) where
  cu i t ht := by
    have := ht.1
    have := hq i
    unfold trial
    fun_prop (disch := positivity)
  cv i t ht := by
    have hf := (factor_deriv p hq ht.1).continuousAt
    unfold trialFlux
    apply ContinuousAt.continuousWithinAt
    fun_prop
  left i := by simp [trialFlux]
  right i := by simp [trialFlux, hh.ne']
  du t ht i := by
    have := hq i
    have := ht.1
    have hl : 0 < 1 - h * t := sub_pos.mpr (by
      rw [mul_comm]; exact (lt_div_iff₀ hh).mp (by simpa using ht.2 : t < 1 / h))
    have hf : 0 < factor p q t := Real.exp_pos _
    have hd := (((hasDerivAt_id' t).const_mul (q i)).const_add 1).const_mul (h + q i)
    convert ((hasDerivAt_id' t).const_mul (2 * e i)).fun_div hd (by positivity) using 1
    · rfl
    unfold kin pot trialFlux
    field_simp
    ring
  dv t ht i := by
    have := hq i
    have := ht.1
    have hd := ((hasDerivAt_id' t).fun_pow 2).const_mul (2 * e i / (h + q i))
    have hl := ((hasDerivAt_id' t).const_mul h).const_sub 1
    convert ((hd.fun_mul hl).fun_mul (factor_deriv p hq ht.1.le)) using 1
    · rfl
    rw [trial_mean p hq hh ht.1.le he]
    simp only [Pi.add_apply, pot, trial, wt, source, residual]
    field_simp
    ring

theorem residual_neg [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hh : 0 < h) (ht : 0 < t) (he : ∀ i, e i ^ 2 = q i * (h + q i))
    (hs : 4 * ∑ i, p i ≤ 1) (hne : 4 * ∑ i, p i < 1 ∨ ∃ i j, q i ≠ q j) :
    pairing p (trial q e h) (residual p q e h) t < 0 := by
  have hw : 0 < wt p q t := mul_pos (by positivity) (Real.exp_pos _)
  have hl := mul_neg_of_pos_of_neg (show 0 < 4 * wt p q t * t by positivity)
    (sub_neg.mpr (sparse_bound hp hq hh ht hs hne))
  convert hl using 1
  unfold pairing
  rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have := hq i
  unfold trial residual
  field_simp
  ring_nf
  rw [he]
  ring

/-- Angular velocity per unit angular momentum is strictly below the
thermal prediction for a sparse active set, except at the equal-charge threshold. -/
theorem below [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hh : 0 < h) (he : ∀ i, e i ^ 2 = q i * (h + q i))
    (hs : 4 * ∑ i, p i ≤ 1) (hne : 4 * ∑ i, p i < 1 ∨ ∃ i j, q i ≠ q j)
    {u v : ι → ℝ → ℝ} {Ω : ℝ → ℝ}
    (U : Forced h⁻¹ p e (kin p q h) (pot p q) (wt p q) u v (source p q e))
    (hc : ContinuousOn Ω (Icc 0 h⁻¹)) (h0 : Ω 0 = 0)
    (ho : ∀ t ∈ Ioo 0 h⁻¹, HasDerivAt Ω (wt p q t * (6 - 4 * chargeSum p e u t)) t) :
    Ω h⁻¹ < refDrag p q h⁻¹ := by
  have P : Positive h⁻¹ p (kin p q h) (pot p q) (wt p q) := by
    refine ⟨by positivity, hp, ?_, ?_, ?_⟩
    · intro t ht i
      have := hq i
      have := ht.1
      have hl : 0 < 1 - h*t := sub_pos.mpr (by
        rw [mul_comm]; exact (lt_div_iff₀ hh).mp (by simpa using ht.2 : t < 1 / h))
      unfold kin pot factor
      positivity
    · intro t ht i
      have := hq i
      have := ht.1
      unfold pot factor
      positivity
    · intro t ht
      unfold wt factor
      positivity
  let D := fun t => (3 / 2 : ℝ) * (Ω t - refDrag p q t)
  have hd : ContinuousOn D (Icc 0 h⁻¹) := by
    refine continuousOn_const.mul (hc.sub ?_)
    exact fun t ht => (continuousWithinAt_const.mul (continuousWithinAt_id.pow 3)).mul
      (factor_deriv p hq ht.1).continuousAt.continuousWithinAt
  have hz : D 0 = 0 := by simp [D, h0, refDrag]
  have H : D h⁻¹ < 0 := by
    apply U.compare (trial_solution p hq hh he) P hd hz
    · intro t ht
      have hd' := (((hasDerivAt_id' t).fun_pow 3).const_mul 2).fun_mul
        (factor_deriv p hq ht.1.le)
      convert ((ho t ht).fun_sub hd').const_mul (3 / 2 : ℝ) using 1
      · rfl
      have hm : pairing p (trial q e h - u) (source p q e) t =
          6 * wt p q t * chargeSum p e (trial q e h - u) t := by
        unfold pairing source chargeSum
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hm, charge_sub, trial_mean p hq hh ht.1.le he]
      unfold wt
      ring
    · intro t ht
      rw [add_sub_cancel_left]
      exact residual_neg hp hq hh ht.1 he hs hne
  unfold D at H
  linarith

end Sparse
end SlowRotation
