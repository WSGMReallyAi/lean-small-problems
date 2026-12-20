module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-! # The local charge map after reduction to a simple mode -/
@[expose] public section
namespace RotationCusp
open Set Filter Topology

/-- Bracket every pair of small charge increments, without assuming
monotonicity for nonzero values of the mean increment. -/
theorem cover (F : ℝ → ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hc : ∀ᶠ m in 𝓝 (0 : ℝ), ContinuousOn (F m) (Icc (-b) b))
    (hl : ContinuousAt (fun m => F m (-b)) 0)
    (hr : ContinuousAt (fun m => F m b) 0)
    (hn : F 0 (-b) < 0) (hp : 0 < F 0 b) :
    ∃ r > 0, ∀ m d : ℝ, |m| < r → |d| < r → ∃ x ∈ Icc (-b) b, F m x = d := by
  have hh : ∀ᶠ m in 𝓝 (0 : ℝ), ContinuousOn (F m) (Icc (-b) b) ∧
      F m (-b) < F 0 (-b) / 2 ∧ F 0 b / 2 < F m b :=
    hc.and ((hl.eventually (gt_mem_nhds (by dsimp; linarith))).and
      (hr.eventually (lt_mem_nhds (by dsimp; linarith))))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min ε (min (-(F 0 (-b) / 2)) (F 0 b / 2)), ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨hε, by linarith, by linarith⟩
  intro m d hm hd
  simp only [lt_min_iff] at hm hd
  obtain ⟨hc', l, r⟩ := he (y := m) (by simpa [Real.dist_eq] using hm.1)
  apply intermediate_value_Icc (show -b ≤ b by linarith) hc'
  exact ⟨by linarith [hd.2.1, neg_le_abs d], by linarith [hd.2.2, le_abs_self d]⟩

/-- A positive zero and its reflected partner, in addition to zero. -/
theorem three (F : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hodd : ∀ t ∈ Icc 0 b, F (-t) = -F t)
    (hn : F a < 0) (hp : 0 < F b) :
    ∃ t ∈ Icc a b, 0 < t ∧ F (-t) = 0 ∧ F 0 = 0 ∧ F t = 0 := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hc (show 0 ∈ Icc (F a) (F b) from
    ⟨hn.le, hp.le⟩)
  have hh := hodd 0 ⟨le_rfl, by linarith⟩
  rw [neg_zero] at hh
  refine ⟨t, ht, ha.trans_le ht.1, ?_, by linarith, hz⟩
  rw [hodd t ⟨ha.le.trans ht.1, ht.2⟩, hz, neg_zero]

/-- A continuous right inverse connecting the two outer branches would
have to traverse a positive amplitude whose image is negative. -/
theorem no_section (F g : ℝ → ℝ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hf : F 0 = 0) (hn : F t < 0) (hl : g (-d) < 0) (hr : t < g d)
    (hs : ∀ y ∈ Icc (-d) d, F (g y) = y) : ¬ ContinuousOn g (Icc (-d) d) := by
  intro hc
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc (by linarith : -d ≤ d) hc
    (show 0 ∈ Icc (g (-d)) (g d) from ⟨hl.le, by linarith⟩)
  have hy0 := hs y hy
  rw [h, hf] at hy0
  subst y
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hd.le
    (hc.mono (Icc_subset_Icc_left (by linarith : -d ≤ 0)))
    (show t ∈ Icc (g 0) (g d) from ⟨by linarith, hr.le⟩)
  have hx' := hs x ⟨by linarith [hx.1], hx.2⟩
  rw [he] at hx'
  linarith [hx.1]

end RotationCusp
