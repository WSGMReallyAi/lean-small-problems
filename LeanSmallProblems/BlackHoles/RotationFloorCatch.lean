module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # One comparison curve tests every later terminal shot
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCatch
open Set Real Finset

/-- While Y lies above a zero shot, its difference plus the penalty
does not decrease. -/
theorem ordered {Y W p q : ℝ} (py : W < Y) (pw : 0 ≤ W)
    (pp : 0 ≤ p) (_pq : 0 ≤ q) (eq : Y ^ 2 + p ^ 2 = W ^ 2 + q ^ 2) :
    0 ≤ -p / 2 - (-q / 2) := by nlinarith

theorem persist {D e d f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (cd : ContinuousOn D (Icc a b)) (ce : ContinuousOn e (Icc a b))
    (dd : ∀ x ∈ Ioo a b, HasDerivAt D (d x) x)
    (de : ∀ x ∈ Ioo a b, HasDerivAt e (f x) x)
    (step : ∀ x ∈ Ioo a b, 0 < D x → 0 ≤ d x + f x)
    (small : ∀ x ∈ Icc a b, e x < D a + e a)
    (pos : 0 < D a) :
    0 < D b := by
  by_contra! bad
  have ex := intermediate_value_Icc' ab.le cd (show (0 : ℝ) ∈ Icc (D b) (D a)
    from ⟨bad,pos.le⟩)
  let s := Icc a b ∩ D ⁻¹' ({0} : Set ℝ)
  have comp : IsCompact s := isCompact_Icc.of_isClosed_subset
    (cd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w,hw,eq⟩ := ex
  obtain ⟨x,hx,first⟩ := comp.exists_isMinOn (show s.Nonempty from ⟨w,hw,eq⟩)
    (continuousOn_id : ContinuousOn (fun t : ℝ => t) s)
  have zero : D x = 0 := hx.2
  have ax : a < x := hx.1.1.lt_of_ne (fun h => by rw [← h] at zero; linarith)
  have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.1.2
  have inside : Ioo a x ⊆ Ioo a b := Ioo_subset_Ioo_right hx.1.2
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope (fun t => D t + e t) (fun t => d t + f t)
    ax ((cd.add ce).mono sub) (fun t ht => (dd t (inside ht)).add (de t (inside ht)))
  have py : 0 < D y := by
    by_contra! ny
    obtain ⟨v,hv,z⟩ := intermediate_value_Icc' hy.1.le
      (cd.mono (Icc_subset_Icc_right (inside hy).2.le))
      (show (0 : ℝ) ∈ Icc (D y) (D a) from ⟨ny,pos.le⟩)
    have h : x ≤ v := first (show v ∈ s from ⟨sub ⟨hv.1,hv.2.trans hy.2.le⟩,z⟩)
    exact hy.2.not_ge (h.trans hv.2)
  have m := step y (inside hy) py
  rw [ey, le_div_iff₀ (sub_pos.mpr ax)] at m
  linarith [small x hx.1]

/-- The nearby zero initial gap is bounded by a square of the thin
length whenever all larger penalized gaps force a contact. -/
theorem scale {C G μ : ℝ} (pc : 0 < C) (pg : 0 < G) (_pm : 0 ≤ μ)
    (fails : ¬ μ < √G / C) : G ≤ C ^ 2 * μ ^ 2 := by
  have k := (div_le_iff₀ pc).mp (not_lt.mp fails)
  nlinarith [sq_sqrt pg.le, pow_le_pow_left₀ (sqrt_nonneg G) k 2]

end RotationFloorCatch
