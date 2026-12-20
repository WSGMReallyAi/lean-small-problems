module
public import LeanSmallProblems.BlackHoles.RotationScaleRate

/-! # Discrete test for axis collapse and the one-scale dichotomy -/
@[expose] public section
noncomputable section
namespace RotationAxisTrace

/-- Once a positive power of the radius is summable, it must tend to zero.
The budget p represents the exponential of the corrected mean. -/
theorem vanish (x p : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hp : ∀ n, 0 ≤ p n) (hx : ∀ n, 0 ≤ x n)
    (h : ∀ n, c * x n ≤ p n - p (n + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ n, ∀ m ≥ n, x m < ε := by
  have hA : Antitone p := by
    apply antitone_nat_of_succ_le
    intro n
    linarith only [h n, mul_nonneg hc.le (hx n)]
  have hb : BddBelow (Set.range p) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact hp n⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt
    (show (⨅ n, p n) < (⨅ n, p n) + c * ε by linarith [mul_pos hc hε])
  refine ⟨n, fun m hm => ?_⟩
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [hA hm, hn, ciInf_le hb (m + 1), h m]

theorem one_scale (good : Prop) (m : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h₁ : good → ∀ ε : ℝ, 0 < ε → ∃ n, ∀ k ≥ n, m k < ε)
    (h₂ : ¬ good → ∃ n, ∀ k ≥ n, c ≤ m k) :
    good ↔ ∀ ε : ℝ, 0 < ε → ∀ n, ∃ k ≥ n, m k < ε := by
  constructor
  · intro h ε he n
    obtain ⟨r, hr⟩ := h₁ h ε he
    exact ⟨max r n, le_max_right _ _, hr _ (le_max_left _ _)⟩
  intro h
  by_contra hb
  obtain ⟨n, hn⟩ := h₂ hb
  obtain ⟨k, hk, hk'⟩ := h c hc n
  exact hk'.not_ge (hn k hk)

theorem cone {u a c p : ℝ} (hp : 0 < p) (h : u ≤ a + c) :
    Real.exp (p * u) ≤ Real.exp (p * c) * Real.exp (p * a) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

end RotationAxisTrace
