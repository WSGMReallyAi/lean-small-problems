module
public import LeanSmallProblems.BlackHoles.RotationFloorReset

/-! # A moving comparison curve for a whole interval of shots
See notes/rotation-shoot.md for the radial hypotheses and analytic steps.
-/
@[expose] public section
noncomputable section
namespace RotationFloorFirstTouch
open Set Real Finset

/-- A shot touching at an interior time and staying on the same side
would violate the strictly positive backward margin. -/
theorem noTouch {D : ℝ → ℝ} {a b : ℝ} (_ab : a < b)
    (safe : ∀ t ∈ Icc a b, 0 ≤ D t)
    (edge : 0 < D b)
    (margin : ∀ t ∈ Ico a b, D t = 0 →
      ∃ r ∈ Ioc t b, ∃ c : ℝ, 0 < c ∧ c * (r - t) ≤ D t)
    {t : ℝ} (ht : t ∈ Icc a b) : 0 < D t := by
  rcases ht.2.eq_or_lt with e|l
  · rwa [e]
  apply (safe t ht).lt_of_ne
  intro he
  obtain ⟨r, hr, c, pc, m⟩ := margin t ⟨ht.1, l⟩ he.symm
  linarith [mul_pos pc (sub_pos.mpr hr.1)]

/-- The minimum is over the entire scalar interval, with W continued by
zero after exit. Pointwise ordering of different shooting parameters
is not required. -/
theorem sweep {a b l r : ℝ} (ab : a < b) (lr : l ≤ r)
    (D : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (cont : ContinuousOn f (Icc l r))
    (attain : ∀ h ∈ Icc l r, ∃ t ∈ Icc a b, D h t = f h)
    (lower : ∀ h ∈ Icc l r, ∀ t ∈ Icc a b, f h ≤ D h t)
    (left : D l a ≤ 0) (right : ∀ t ∈ Icc a b, 0 ≤ D r t)
    (edge : ∀ h ∈ Icc l r, 0 < D h b)
    (back : ∀ h ∈ Icc l r, (∀ t ∈ Icc a b, 0 ≤ D h t) →
      ∀ t ∈ Ico a b, D h t = 0 →
      ∃ u ∈ Ioc t b, ∃ c : ℝ, 0 < c ∧ c * (u - t) ≤ D h t) :
    False := by
  have fl := (lower l (left_mem_Icc.mpr lr) a (left_mem_Icc.mpr ab.le)).trans left
  obtain ⟨s, hs, es⟩ := attain r (right_mem_Icc.mpr lr)
  have fr : 0 ≤ f r := es ▸ right s hs
  obtain ⟨h, hh, eq⟩ := intermediate_value_Icc lr cont (show (0 : ℝ) ∈ Icc (f l) (f r)
    from ⟨fl, fr⟩)
  obtain ⟨t, ht, et⟩ := attain h hh
  have lo : ∀ u ∈ Icc a b, 0 ≤ D h u := fun u hu => eq ▸ lower h hh u hu
  have p := noTouch ab lo (edge h hh) (back h hh lo) ht
  linarith

theorem contact {p V W : ℝ} (_pw : 0 ≤ W) (pv : 0 < V) (pp : 0 < p)
    (shell : W ^ 2 + p ^ 2 = V ^ 2) : 0 < V - W := by nlinarith

end RotationFloorFirstTouch
