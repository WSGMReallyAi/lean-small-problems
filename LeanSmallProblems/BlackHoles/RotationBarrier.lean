module
public import LeanSmallProblems.BlackHoles.RotationKerr

/-! # A degenerate boundary estimate on the full exterior

In x = h/r the operator is x² ∂x ((1-x) ∂x) + ∂y ((1-y²) ∂y).
The first lemma treats endpoints where the flux weight vanishes.
-/
@[expose] public section
noncomputable section
namespace RotationBarrier
open Set Topology Filter

/-- At a maximum, the derivative of a weighted flux cannot be positive.
Either the derivative of the function vanishes, or the weight does. -/
theorem flux {l u x A : ℝ} {f v p : ℝ → ℝ}
    (hlu : l < u) (hx : x ∈ Icc l u) (hc : ContinuousOn f (Icc l u))
    (hv : ∀ t ∈ Ioo l u, HasDerivAt f (v t) t)
    (hp : ∀ t ∈ Ioo l u, 0 ≤ p t)
    (he : (x = l ∨ x = u) → p x = 0)
    (hA : HasDerivAt (fun t => p t * v t) A x)
    (hm : IsMaxOn f (Icc l u) x) : A ≤ 0 := by
  have hz : p x * v x = 0 := by
    by_cases h : x = l ∨ x = u
    · rw [he h, zero_mul]
    push Not at h
    have hi : x ∈ Ioo l u := ⟨hx.1.lt_of_ne h.1.symm, hx.2.lt_of_ne h.2⟩
    rw [(hm.isLocalMax (Icc_mem_nhds hi.1 hi.2)).hasDerivAt_eq_zero (hv x hi), mul_zero]
  by_contra! h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hA) (lt_mem_nhds h)
  obtain ⟨s, hs, hs'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨a, b, hab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hd (t : ℝ) (ht : t ∈ Ioo a b) (hn : t ≠ x) : 0 < p t * v t / (t - x) := by
    have hu : 0 < slope (fun t => p t * v t) x t := hs' ⟨sub ht, hn⟩
    simpa only [slope_def_field, hz, sub_zero] using hu
  rcases hx.1.eq_or_lt with heq | hlt
  · subst x
    let w := min b u
    have hw : l < w := lt_min hab.2 hlu
    have hw' : w ≤ u := min_le_right _ _
    obtain ⟨c, hcc, hdv⟩ := exists_hasDerivAt_eq_slope f v hw
      (hc.mono (Icc_subset_Icc_right hw')) (fun t h => hv t ⟨h.1, h.2.trans_le hw'⟩)
    have hn : v c ≤ 0 := hdv.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm (show w ∈ Icc l u from ⟨hw.le, hw'⟩))) (sub_nonneg.mpr hw.le))
    have hpc := hp c ⟨hcc.1, hcc.2.trans_le hw'⟩
    exact (hd c ⟨hab.1.trans hcc.1, hcc.2.trans_le (min_le_left _ _)⟩ hcc.1.ne').not_ge
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpc hn)
        (sub_nonneg.mpr hcc.1.le))
  · let w := max a l
    have hw : w < x := max_lt hab.1 hlt
    have hw' : l ≤ w := le_max_right _ _
    obtain ⟨c, hcc, hdv⟩ := exists_hasDerivAt_eq_slope f v hw
      (hc.mono (Icc_subset_Icc hw' hx.2)) (fun t h =>
        hv t ⟨hw'.trans_lt h.1, h.2.trans_le hx.2⟩)
    have hn : 0 ≤ v c := hdv.ge.trans' (div_nonneg
      (sub_nonneg.mpr (hm (show w ∈ Icc l u from ⟨hw', hw.le.trans hx.2⟩)))
      (sub_nonneg.mpr hw.le))
    have hpc := hp c ⟨hw'.trans_lt hcc.1, hcc.2.trans_le hx.2⟩
    exact (hd c ⟨(le_max_left _ _).trans_lt hcc.1, hcc.2.trans hab.2⟩ hcc.2.ne).not_ge
      (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hpc hn) (sub_nonpos.mpr hcc.2.le))

abbrev Point := ℝ × ℝ
def box : Set Point := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- Data of a C² profile on x > 0, continuous at infinity. -/
structure Field where
  f : Point → ℝ
  dx : Point → ℝ
  dy : Point → ℝ
  A : Point → ℝ
  B : Point → ℝ
  cont : ContinuousOn f box
  infinity : ∀ y ∈ Icc (-1 : ℝ) 1, f (0, y) = 0
  dr : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun t => f (t, y)) (dx (x, y)) x
  da : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (fun t => f (x, t)) (dy (x, y)) y
  fr : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun t => (1 - t) * dx (t, y)) (A (x, y)) x
  fa : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun t => (1 - t ^ 2) * dy (x, t)) (B (x, y)) y

def Field.lap (u : Field) (z : Point) := z.1 ^ 2 * u.A z + u.B z


theorem comparison (u : Field) (s K : ℝ)
    (hs : ∀ z ∈ box, 0 < z.1 → -(K * z.1 ^ 2) ≤ s * u.lap z)
    (z : Point) (hz : z ∈ box) : s * u.f z ≤ K * z.1 := by
  by_contra! h
  have hx : 0 < z.1 := by
    rcases hz.1.1.eq_or_lt with he | he
    · have hf : u.f z = 0 := by
        simpa only [he, Prod.mk.eta] using u.infinity z.2 hz.2
      rw [hf, ← he, mul_zero, mul_zero] at h
      exact (lt_irrefl _ h).elim
    · exact he
  obtain ⟨c, hc, hc'⟩ := exists_between ((lt_div_iff₀ hx).mpr h)
  let g : Point → ℝ := fun w => s * u.f w - c * w.1
  have hcont : ContinuousOn g box :=
    (continuousOn_const.mul u.cont).sub (continuousOn_const.mul continuous_fst.continuousOn)
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x,y⟩, hp, hm⟩ := hbox.exists_isMaxOn ⟨z, hz⟩ hcont
  have hpos : 0 < g (x,y) := (sub_pos.mpr ((lt_div_iff₀ hx).mp hc')).trans_le (hm hz)
  have hy : y ∈ Icc (-1 : ℝ) 1 := hp.2
  have hx' : x ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨hp.1.1.lt_of_ne ?_, hp.1.2⟩
    change 0 ≠ x
    rintro rfl
    simp [g, u.infinity y hy] at hpos
  have hrad : s * u.A (x,y) + c ≤ 0 := by
    apply flux (f := fun t => g (t,y)) (v := fun t => s * u.dx (t,y) - c)
      (p := fun t => 1 - t) zero_lt_one (show x ∈ Icc (0 : ℝ) 1 from hp.1)
    · exact hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, hy⟩)
    · intro t ht
      simpa using ((u.dr t ht y hy).const_mul s).fun_sub ((hasDerivAt_id' t).const_mul c)
    · intro t ht
      exact sub_nonneg.mpr ht.2.le
    · rintro (h0|h1)
      · exact (hx'.1.ne' h0).elim
      · simp [h1]
    · have hd := ((u.fr x hx' y hy).const_mul s).fun_sub
        (((hasDerivAt_id' x).const_sub 1).const_mul c)
      convert hd using 1
      · funext; ring
      · ring
    · intro t ht
      exact hm (show (t,y) ∈ box from ⟨ht,hy⟩)
  have hang : s * u.B (x,y) ≤ 0 := by
    apply flux (f := fun t => g (x,t)) (v := fun t => s * u.dy (x,t))
      (p := fun t => 1 - t ^ 2) (by norm_num) hy
    · exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hp.1,h⟩)
    · intro t ht
      exact ((u.da x hx' t ht).const_mul s).sub_const (c * x)
    · intro t ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)]
    · rintro (h1|h1) <;> norm_num [h1]
    · convert (u.fa x hx' y hy).const_mul s using 1
      funext; ring
    · intro t ht
      exact hm (show (x,t) ∈ box from ⟨hp.1, ht⟩)
  have lower := hs (x,y) hp hx'.1
  change -(K * x ^ 2) ≤ s * (x ^ 2 * u.A (x,y) + u.B (x,y)) at lower
  linarith [mul_le_mul_of_nonneg_left hrad (sq_nonneg x),
    mul_lt_mul_of_pos_right hc (pow_pos hx'.1 2)]

/-- Uniform sharp estimate, including the horizon and both poles. -/
theorem bound (u : Field) (K : ℝ)
    (h : ∀ z ∈ box, 0 < z.1 → |u.lap z| ≤ K * z.1 ^ 2)
    (z : Point) (hz : z ∈ box) : |u.f z| ≤ K * z.1 := by
  have hp := comparison u 1 K (fun w hw hx => by simpa using (abs_le.mp (h w hw hx)).1) z hz
  have hn := comparison u (-1) K (fun w hw hx => by
    simpa using (neg_le_neg (abs_le.mp (h w hw hx)).2)) z hz
  rw [abs_le]
  constructor <;> linarith


/-- Sharp lower bound on the Kerr response. R = r + P - h, where
P is the outer Boyer–Lindquist horizon and h is the Weyl rod length. -/
theorem kerr_lower {M a P h r y : ℝ} (hh : 0 < h) (hr : h ≤ r) (hp : h ≤ P)
    (hm : 2 * M = 2 * P - h) (ha : a ^ 2 = P * (P - h)) (hy : y ^ 2 ≤ 1) :
    let R := r + P - h
    (h / r) / (2 * M ^ 2) ≤ R / (M * (R ^ 2 + a ^ 2 * y ^ 2)) := by
  intro R
  have hM : 0 < M := by linarith
  have hR : P ≤ R := by unfold R; linarith
  have hP := hh.trans_le hp
  have hR' := hP.trans_le hR
  have hr' := hh.trans_le hr
  have h1 : a ^ 2 * y ^ 2 ≤ R * (P - h) := by
    calc
      _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hy (sq_nonneg a)
      _ ≤ _ := by rw [mul_one, ha]; exact mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hp)
  have h2 : h * (R + (P - h)) ≤ 2 * M * r := by
    rw [hm]
    unfold R
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp)]
  have h3 : h * (R ^ 2 + a ^ 2 * y ^ 2) ≤ 2 * M * r * R := by
    linarith [mul_le_mul_of_nonneg_left h1 hh.le, mul_le_mul_of_nonneg_right h2 hR'.le]
  field_simp
  linarith

/-- For S = ‖B‖², w = ⟨B,σ⟩, the residual is w plus the positive
Kerr factor times S. A sufficiently small source gives strict negativity
at every finite point. The constant is independent of how small S is. -/
theorem alignment (u : Field) {K S M a P h r y w : ℝ}
    (hh : 0 < h) (hr : h ≤ r) (hp : h ≤ P) (hm : 2 * M = 2 * P - h)
    (ha : a ^ 2 = P * (P - h)) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hS : 0 < S) (hk : K < 1 / (2 * M ^ 2))
    (hf : ∀ z ∈ box, 0 < z.1 → |u.lap z| ≤ K * S * z.1 ^ 2)
    (he : u.f (h / r, y) = w +
      S * ((r + P - h) / (M * ((r + P - h) ^ 2 + a ^ 2 * y ^ 2)))) : w < 0 := by
  have hr' := hh.trans_le hr
  have hx : 0 < h / r := div_pos hh hr'
  have hz : (h / r, y) ∈ box := ⟨⟨hx.le, (div_le_one hr').mpr hr⟩, hy⟩
  have hy' : y ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
  have h1 := mul_le_mul_of_nonneg_left (kerr_lower hh hr hp hm ha hy') hS.le
  have h2 := (abs_le.mp (bound u (K * S) hf _ hz)).2
  rw [he] at h2
  have h3 : K * S * (h / r) < S * (h / r / (2 * M ^ 2)) := by
    convert mul_lt_mul_of_pos_right hk (mul_pos hS hx) using 1 <;> ring
  dsimp only at h1 h2
  linarith

end RotationBarrier
