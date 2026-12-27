module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeAngle

/-! # Backwards comparison across two normalised plateau trees
The scalar comparison needs no positive lower bound on either speed.
-/
@[expose] public section
noncomputable section
namespace RotationFloorDistortion
open Real Set

/-- First level contact avoids differentiating the positive part at zero. -/
theorem reverseBound {l r ε : ℝ} {D v : ℝ → ℝ}
    (lr : l ≤ r) (pe : 0 ≤ ε) (cont : ContinuousOn D (Icc l r))
    (der : ∀ x ∈ Ioo l r, HasDerivAt D (v x) x)
    (mono : ∀ x ∈ Ioo l r, 0 ≤ D x → -ε ≤ v x) :
    D l ≤ |D r| + ε * (r - l) := by
  have inc := mul_nonneg pe (sub_nonneg.mpr lr)
  by_cases h : D l ≤ |D r|
  · linarith
  let s := Icc l r ∩ D ⁻¹' Iic |D r|
  have cs : IsCompact s :=
    isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨b, hb, hmin⟩ := cs.exists_isLeast ⟨r, ⟨lr, le_rfl⟩, le_abs_self _⟩
  have db : D b ≤ |D r| := hb.2
  have lb : l < b := lt_of_le_of_ne hb.1.1 (fun e => h (e.symm ▸ db))
  have sub : Icc l b ⊆ Icc l r := Icc_subset_Icc_right hb.1.2
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope D v lb (cont.mono sub)
    (fun y hy => der y ⟨hy.1, hy.2.trans_le hb.1.2⟩)
  have xr := hx.2.trans_le hb.1.2
  have dx : |D r| < D x := lt_of_not_ge fun k =>
    hx.2.not_ge (hmin (show x ∈ s from ⟨⟨hx.1.le, xr.le⟩, k⟩))
  have z := mono x ⟨hx.1, xr⟩ ((abs_nonneg _).trans dx.le)
  rw [he, le_div_iff₀ (sub_pos.mpr lb)] at z
  linarith [mul_le_mul_of_nonneg_left hb.1.2 pe]

theorem oneSide {d e Y Z b c u v ε : ℝ}
    (small : d * (Y + Z) ≤ 2) (order : Z ≤ Y)
    (pu : 0 ≤ u) (pe : 0 ≤ ε)
    (sh : u ^ 2 = 2 * Y - d * Y ^ 2 - b)
    (sh' : v ^ 2 = 2 * Z - e * Z ^ 2 - c)
    (error : (d - e) * Z ^ 2 + (b - c) ≤ ε ^ 2) :
    -ε ≤ u - v := by
  have hu : v ^ 2 ≤ u ^ 2 + ε ^ 2 := by
    nlinarith only [sh, sh', error, mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr small)]
  nlinarith [mul_nonneg pu pe]

theorem platform {l r ε : ℝ} (lr : l ≤ r) (pe : 0 ≤ ε)
    {D v : ℝ → ℝ} (cont : ContinuousOn D (Icc l r))
    (der : ∀ x ∈ Ioo l r, HasDerivAt D (v x) x)
    (pos : ∀ x ∈ Ioo l r, 0 ≤ D x → -ε ≤ v x)
    (neg : ∀ x ∈ Ioo l r, D x ≤ 0 → v x ≤ ε) :
    |D l| ≤ |D r| + ε * (r - l) := by
  have b := reverseBound (D := fun x => -D x) (v := fun x => -v x) lr pe cont.neg
    (fun x hx => (der x hx).neg)
    (fun x hx h => neg_le_neg (neg x hx (neg_nonneg.mp h)))
  rw [abs_neg] at b
  exact abs_le.mpr ⟨neg_le.mp b, reverseBound lr pe cont der pos⟩

theorem quotient {u v q r c ε η : ℝ} (pc : 0 < c) (lo : c ≤ q) (lo' : c ≤ r)
    (size : |v| ≤ 2) (num : |u - v| ≤ ε) (den : |q - r| ≤ η) :
    |u / q - v / r| ≤ ε / c + 2 * η / (c * c) := by
  have pq := pc.trans_le lo
  have pr := pc.trans_le lo'
  rw [show u / q - v / r = (u - v) / q + v * (r - q) / (q * r) by
    field_simp; ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos pq]
    have ne := (abs_nonneg _).trans num
    gcongr
  · rw [abs_div, abs_mul, abs_sub_comm r q, abs_of_pos (mul_pos pq pr)]
    have nn := (abs_nonneg _).trans den
    gcongr

open Finset

/-- The two endpoint errors are summable uniformly in the length n. -/
theorem alongWord {u v : ℕ → ℝ} {n : ℕ} {r C : ℝ} (pr : 0 ≤ r)
    (small : r < 1) (pc : 0 ≤ C)
    (step : ∀ j < n, |u j - v j| ≤ C * (r ^ j + r ^ (n - 1 - j))) :
    |∑ j ∈ range n, u j - ∑ j ∈ range n, v j| ≤ C * (2 * (1 - r)⁻¹) := by
  have sm := summable_geometric_of_lt_one pr small
  have bd := sm.sum_le_tsum (range n) (fun j _ => pow_nonneg pr j)
  rw [tsum_geometric_of_lt_one pr small] at bd
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (fun j hj => step j (mem_range.mp hj))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_range_reflect (fun i => r ^ i)]
  exact mul_le_mul_of_nonneg_left (by linarith) pc

end RotationFloorDistortion
