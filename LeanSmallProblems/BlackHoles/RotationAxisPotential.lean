module
public import LeanSmallProblems.BlackHoles.RotationRodDecay

/-! # The correction to radial monotonicity is one nonnegative source -/
@[expose] public section
noncomputable section
namespace RotationAxisPotential
open Filter Topology Set

theorem weights (a electric magnetic twist : ℝ) :
    2 * a * electric + 2 * a * magnetic + 4 * a * twist =
      a * (2 * (electric + magnetic) + 4 * twist) := by ring

theorem variation {a E D N M r : ℝ} (hr : 0 < r)
    (h : 0 = -E + a * M + r * (D - 2 * N)) :
    (r * D - E) / r ^ 2 + a * M / r ^ 2 = 2 * N / r := by
  field_simp
  linarith

/-- Radial monotonicity with a summable error. d is the energy divided by
radius, m is the integrated source correction and n is the radial dissipation. -/
theorem density {d m n : ℕ → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i, d (i + 1) + n i = d i + m i) (hs : Summable m) :
    ∃ L ≥ (0 : ℝ), Tendsto d atTop (𝓝 L) ∧ Tendsto n atTop (𝓝 0) := by
  let s (i : ℕ) := ∑ j ∈ Finset.range i, m j
  let f (i : ℕ) := d i - s i
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    unfold f s
    rw [Finset.sum_range_succ]
    linarith [h i, hn i]
  have hb : BddBelow (Set.range f) := by
    refine ⟨-(∑' j, m j), ?_⟩
    rintro _ ⟨i,rfl⟩
    have he : s i ≤ ∑' j, m j := hs.sum_le_tsum _ (fun j _ => hm j)
    unfold f
    linarith [hd i]
  let L := (⨅ i, f i) + ∑' j, m j
  have ht : Tendsto d atTop (𝓝 L) := by
    have h1 := (tendsto_atTop_ciInf ha hb).add hs.hasSum.tendsto_sum_nat
    simpa only [f,s,sub_add_cancel] using h1
  refine ⟨L,ge_of_tendsto ht (Eventually.of_forall hd),ht,?_⟩
  have he : n = fun i => d i + m i - d (i + 1) := by
    funext i
    linarith [h i]
  rw [he]
  simpa using (ht.add hs.tendsto_atTop_zero).sub (ht.comp (tendsto_add_atTop_nat 1))

/-- The vanishing source and a good comparison sphere suffice to rule out
a positive limiting density. -/
theorem remove {d m n : ℕ → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (h : ∀ i, d (i + 1) + n i = d i + m i) (hs : Summable m)
    (fill : ∀ L : ℝ, Tendsto d atTop (𝓝 L) → Tendsto n atTop (𝓝 0) →
      Tendsto m atTop (𝓝 0) → ∀ ε > (0 : ℝ), ∃ᶠ j in atTop, d j ≤ ε) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨L,hl,ht,hz⟩ := density hd hm hn h hs
  rcases hl.eq_or_lt with he | hp
  · rwa [he]
  obtain ⟨j,hj,hh⟩ := ((fill L ht hz hs.tendsto_atTop_zero (L / 2) (by linarith)).and_eventually
    (ht.eventually (lt_mem_nhds (show L / 2 < L by linarith)))).exists
  exact False.elim (not_lt_of_ge hj hh)

/-- On the annulus of radii R and 2R the potential controls the inner mass. -/
theorem annulus {M R s : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hs : R ≤ s) (hu : s ≤ 2 * R) :
    M / (4 * R ^ 2) ≤ M / s ^ 2 := by
  have hp := hR.trans_le hs
  gcongr
  nlinarith

/-- A point mass of the unweighted density costs a positive amount on
each good radius. The upper bound tends to zero with the tube energy. -/
theorem cover {ι : Type*} (s : Finset ι) (r mass : ι → ℝ) {ε B : ℝ}
    (he : 0 < ε) (hd : ∀ i ∈ s, ε * r i ≤ mass i)
    (ht : ∑ i ∈ s, mass i ≤ B) :
    ∑ i ∈ s, 10 * r i ≤ 10 * B / ε := by
  have h := (Finset.sum_le_sum hd).trans ht
  rw [← Finset.mul_sum] at h
  rw [← Finset.mul_sum, le_div_iff₀ he]
  linarith

end RotationAxisPotential
