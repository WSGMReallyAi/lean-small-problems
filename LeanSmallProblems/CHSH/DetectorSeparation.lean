module
public import LeanSmallProblems.CHSH.DetectorHull

/-! # Every forbidden click law is detected at a finite repetition length -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]

def normOne (z : Mask X) := ∑ x, ∑ w, |z x w|

omit [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)] in
theorem normOne_nonneg (z : Mask X) : 0 ≤ normOne z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- From a signed separating inequality on legal masks to an inequality
valid on arbitrary complete local response tables. -/
theorem ValidPrice.deterministic {z : Mask X} (h : ValidPrice z) {t : ℕ}
    (d : Response X (Strings X t)) :
    ∑ x, z x (detected (ask d x)) ≤ normOne z * ∑ x, charge x (ask d x) := by
  by_cases hd : Allowed (clicks d)
  · exact (h _ hd).trans (mul_nonneg (normOne_nonneg _) (sum_nonneg
      fun y _ => charge_nonneg y (ask d y)))
  obtain ⟨x, hx⟩ := charge_detects d hd
  have H : 1 ≤ ∑ y, charge y (ask d y) :=
    hx.trans (single_le_sum (fun y _ => charge_nonneg y (ask d y)) (mem_univ x))
  have hz : ∑ x, z x (detected (ask d x)) ≤ normOne z :=
    sum_le_sum fun y _ => (le_abs_self _).trans
      (single_le_sum (fun w _ => abs_nonneg (z y w)) (mem_univ (detected (ask d y))))
  exact hz.trans (le_mul_of_one_le_right (normOne_nonneg _) H)

theorem price_bound {T z : Mask X} (ht : Stochastic T) (hz : ValidPrice z) {t : ℕ}
    (h : Local (probe X t) T) :
    value T z ≤ normOne z * ((Fintype.card (∀ i, X i) : ℝ) *
                        ((Fintype.card (Link X) : ℝ) * (49 / 50) ^ t)) := by
  obtain ⟨L, hL⟩ := h
  let d : ℝ := (Fintype.card (Link X) : ℝ) * (49 / 50) ^ t
  have pe (x) : L.E (fun u => z x (detected (ask u x))) = ∑ w, T x w * z x w := by
    rw [hL x (fun a => z x (detected a))]
    simp only [detected_blank, Prob.const]
  have ce (x) : L.E (fun u => charge x (ask u x)) ≤ d := by
    rw [hL x (charge x)]
    calc
      _ ≤ ∑ w, T x w * d := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (probe_estimate x w t) (ht.1 x w)
      _ = d := by rw [← sum_mul, ht.2 x, one_mul]
  have hu := L.mono (fun u => hz.deterministic (t := t) u)
  rw [L.scale, L.linear_sum, L.linear_sum] at hu
  simp_rw [pe] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (normOne_nonneg _))
  simpa [d] using sum_le_sum (s := univ) (fun x _ => ce x)

/-- The needed number of copies may depend on T, while one sequence of experiments
is used for all the tables T. -/
theorem hull_of_probes {T : Mask X} (ht : Stochastic T)
    (hl : ∀ t : ℕ, Local (probe X t) T) : Hull T := by
  refine hull_of_prices ht fun z hz => ?_
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 49 / 50)
    (by norm_num)
  have hh := ((h.const_mul (Fintype.card (Link X) : ℝ)).const_mul
    (Fintype.card (∀ i, X i) : ℝ)).const_mul (normOne z)
  simpa using ge_of_tendsto' hh (fun t => price_bound ht hz (hl t))

theorem finite_witness {T : Mask X} (ht : Stochastic T) (h : ¬Hull T) :
    ∃ t : ℕ, ¬ Local (probe X t) T := by
  by_contra! hn
  exact h (hull_of_probes ht hn)

end CHSH.Detector
