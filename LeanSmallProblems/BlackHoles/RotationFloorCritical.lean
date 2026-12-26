module
public import LeanSmallProblems.BlackHoles.RotationFloorGap
public import Mathlib.Data.Set.Card

/-! # From critical radii to exceptional masses

The geometric reduction and the critical-value theorems are external inputs.
K consists of radii, including the limiting radius of one minimizer.
See notes/rotation-prior.md for the precise analytic hypotheses.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCritical
open Set MeasureTheory

variable {E : ℝ → ℝ} {K B : Set ℝ} {w a : ℝ}

theorem cutoffLipschitz
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → 0 ≤ E y - E x ∧ E y - E x ≤ y - x) :
    LipschitzOnWith 1 E (Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h₁,h₂⟩ := h x y hx hxy
    rw [abs_of_nonpos (by linarith : E x - E y ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith
  · obtain ⟨h₁,h₂⟩ := h y x hy hyx
    rw [abs_of_nonneg h₁, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h₂

theorem transfer (hE : LipschitzOnWith 1 E (Ici 0))
    (hb : ∀ m ∈ B, ∃ r ∈ K, 0 < r ∧ E r = m) : dimH B ≤ dimH K := by
  have hs : B ⊆ E '' (K ∩ Ici 0) := by
    intro m hm
    obtain ⟨r,hr,hp,he⟩ := hb m hm
    exact ⟨r,⟨hr,hp.le⟩,he⟩
  exact (dimH_mono hs).trans
    (((hE.mono inter_subset_right).dimH_image_le).trans (dimH_mono inter_subset_left))

theorem plusEnds {P : Set ℝ} (hp : P.Finite) (hk : dimH K = 0)
    (hE : LipschitzOnWith 1 E (Ici 0))
    (hb : ∀ m ∈ B, ∃ r ∈ K ∪ P, 0 < r ∧ E r = m) : dimH B = 0 := by
  have hd := transfer hE hb
  rw [dimH_union, hk, hp.dimH_zero, max_self] at hd
  exact le_antisymm hd bot_le

theorem excludeMin (hw : E a ≤ w)
    (hb : ∀ m ∈ B, w < m ∧ ∃ r ∈ K, E r = m) : B ⊆ E '' (K \ {a}) := by
  intro m hm
  obtain ⟨h, r, hr, he⟩ := hb m hm
  refine ⟨r,⟨hr,?_⟩,he⟩
  intro hmem
  have : r = a := hmem
  subst r
  linarith

theorem finiteCount (hk : K.Finite) (ha : a ∈ K) (hw : E a ≤ w)
    (hb : ∀ m ∈ B, w < m ∧ ∃ r ∈ K, E r = m) :
    B.Finite ∧ B.ncard ≤ K.ncard - 1 := by
  have hs := excludeMin hw hb
  have hfin := (hk.sdiff (t := {a})).image E
  refine ⟨hfin.subset hs, (ncard_le_ncard hs hfin).trans ?_⟩
  rw [← ncard_sdiff_singleton_of_mem ha]
  exact ncard_image_le hk.sdiff

theorem oneLevel (ha : a ∈ K) (hk : K.Subsingleton) (hw : E a ≤ w)
    (hb : ∀ m ∈ B, w < m ∧ ∃ r ∈ K, E r = m) : B = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
  obtain ⟨r,⟨hr,hne⟩,_⟩ := excludeMin hw hb hm
  exact hne (hk hr ha)

theorem tailAbsorption {A D c : ℝ} (hs : c * D ≤ 1 / 4)
    (ha : 0 ≤ A) (he : A ≤ c * D + c * D * A) : A ≤ 2 * c * D := by
  nlinarith [mul_le_mul_of_nonneg_right hs ha]

end RotationFloorCritical
