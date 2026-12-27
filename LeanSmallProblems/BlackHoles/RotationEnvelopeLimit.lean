module
public import LeanSmallProblems.BlackHoles.RotationWorkScale

/-! # What a decreasing hierarchy of outer approximations certifies
The analytic compactness and recovery arguments supply the limiting
constraints. Only the finite-dimensional vector of energy caps is retained.
-/
@[expose] public section
noncomputable section
namespace RotationEnvelopeLimit
open Set

variable {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
variable (hd : Antitone K) (hc : ∀ n, IsCompact (K n)) (hf : ∀ n, IsClosed (K n))

include hd hc hf in
theorem eventually_inside {V : Set X} (ho : IsOpen V)
    (hs : ∀ x, (∀ n, x ∈ K n) → x ∈ V) : ∃ N, ∀ n ≥ N, K n ⊆ V := by
  have sub : (⋂ i, K i) ⊆ V := fun x h => hs x (mem_iInter.mp h)
  obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact' hd.directed_ge hc hf
    (ho.mem_nhdsSet.mpr sub)
  exact ⟨N, fun _ h => (hd h).trans hN⟩

include hd hc hf in
/-- A common total and a common numerator need not be individually
unique. Their ratio is recovered to any precision if it is single-valued
and every limiting cap has nonzero total. -/
theorem recover {num den : X → ℝ} (ha : Continuous num) (hb : Continuous den)
    {q ε : ℝ} (he : 0 < ε)
    (hs : ∀ x, (∀ n, x ∈ K n) → den x ≠ 0 ∧ num x / den x = q) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ K n, den x ≠ 0 ∧ |num x / den x - q| < ε := by
  let V := {x | |num x - q * den x| < ε * |den x|}
  have ho : IsOpen V := isOpen_lt (ha.sub (continuous_const.mul hb)).abs
    (continuous_const.mul hb.abs)
  have hi (x : X) (h : ∀ n, x ∈ K n) : x ∈ V := by
    obtain ⟨hn, hq⟩ := hs x h
    change |num x - q * den x| < ε * |den x|
    rw [(div_eq_iff hn).mp hq, sub_self, abs_zero]
    exact mul_pos he (abs_pos.mpr hn)
  obtain ⟨N, hN⟩ := eventually_inside hd hc hf ho hi
  refine ⟨N, fun n hn x hx => ?_⟩
  have h : |num x - q * den x| < ε * |den x| := hN n hn hx
  have hnz : den x ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero, mul_zero] at h
    exact not_lt_of_ge (abs_nonneg _) h
  refine ⟨hnz, ?_⟩
  rw [div_sub' hnz, abs_div, mul_comm (den x) q]
  exact (div_lt_iff₀ (abs_pos.mpr hnz)).mpr h

end RotationEnvelopeLimit
