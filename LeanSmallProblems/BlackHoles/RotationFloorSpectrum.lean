module
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic

/-! # Choosing the peak and the meeting height of two pressure profiles

Here D is the zero of the pressure P, x is resolution divided by tree depth,
and θ is the cost of reaching a block divided by its depth.
See notes/rotation-pressure.md for the passage from word counts to this profile.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSpectrum
open Set

def score (P : ℝ → ℝ) (θ x p : ℝ) : ℝ :=
  (p * max (x - θ) 0 + P p) / x

def profile (P : ℝ → ℝ) (D θ x : ℝ) : ℝ :=
  sInf (score P θ x '' Icc 0 D)

variable {P : ℝ → ℝ} {D θ x y α β a u v : ℝ}

theorem leProfile (hd : 0 ≤ D) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p) (hx : 0 < x) :
    y ≤ profile P D θ x ↔
      ∀ p ∈ Icc 0 D, y * x ≤ p * max (x - θ) 0 + P p := by
  have bdd : BddBelow (score P θ x '' Icc 0 D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, h, rfl⟩
    exact div_nonneg (add_nonneg (mul_nonneg h.1 (le_max_right ..)) (hp p h)) hx.le
  constructor
  · intro h p hmem
    exact (le_div_iff₀ hx).mp (h.trans
      (csInf_le bdd (mem_image_of_mem _ hmem)))
  · intro h
    apply le_csInf ((nonempty_Icc.mpr hd).image _)
    rintro _ ⟨p, hmem, rfl⟩
    exact (le_div_iff₀ hx).mpr (h p hmem)

/-- The left secants produce a negative supporting slope without a
differentiability hypothesis. -/
theorem support (cv : ConvexOn ℝ (Icc 0 D) P)
    (ha : 0 < α) (had : α < D) (lt : P D < P α) :
    ∃ a : ℝ, a < 0 ∧ ∀ p ∈ Icc 0 D, P α + a * (p - α) ≤ P p := by
  let S := (fun p => (P α - P p) / (α - p)) '' Ico 0 α
  have ne : S.Nonempty := (nonempty_Ico.mpr ha).image _
  have ub (p : ℝ) (h : p ∈ Icc 0 D) (ht : α < p) :
      sSup S ≤ (P p - P α) / (p - α) := by
    apply csSup_le ne
    rintro _ ⟨t, ht', rfl⟩
    exact cv.slope_mono_adjacent ⟨ht'.1, (ht'.2.trans had).le⟩ h ht'.2 ht
  have top : D ∈ Icc 0 D := ⟨(ha.trans had).le, le_rfl⟩
  refine ⟨sSup S, (ub D top had).trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr had)), ?_⟩
  intro p h
  rcases lt_trichotomy p α with hlt | rfl | hgt
  · have bdd : BddAbove S := by
      refine ⟨(P D - P α) / (D - α), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact cv.slope_mono_adjacent ⟨ht.1, (ht.2.trans had).le⟩ top ht.2 had
    have l : (P α - P p) / (α - p) ≤ sSup S :=
      le_csSup bdd ⟨p, ⟨h.1, hlt⟩, rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp l]
  · simp
  · linarith only [(le_div_iff₀ (sub_pos.mpr hgt)).mp (ub p h hgt)]

/-- A negative supporting slope a gives the maximizing scale θ - a. -/
theorem peakAt (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p) (hd : P D = 0)
    (ha : α ∈ Icc 0 D) (ht : 0 ≤ θ) (ratio : P α = α * θ)
    (neg : a < 0) (low : ∀ p ∈ Icc 0 D, P α + a * (p - α) ≤ P p) :
    IsGreatest (profile P D θ '' Ioi 0) α := by
  have pd := ha.1.trans ha.2
  have bound (x : ℝ) (hx : 0 < x) : profile P D θ x ≤ α := by
    have h := (leProfile (θ := θ) pd hp hx).mp le_rfl
    apply (mul_le_mul_iff_left₀ hx).mp
    rcases le_total x θ with he|he
    · have t := h D ⟨pd, le_rfl⟩
      rw [hd, max_eq_right (sub_nonpos.mpr he), mul_zero, add_zero] at t
      exact t.trans (mul_nonneg ha.1 hx.le)
    · have t := h α ha
      rw [ratio, max_eq_left (sub_nonneg.mpr he)] at t
      linarith only [t]
  constructor
  · have pos : 0 < θ - a := sub_pos.mpr (neg.trans_le ht)
    refine ⟨θ - a, pos, le_antisymm (bound _ pos) ?_⟩
    apply (leProfile pd hp pos).mpr
    intro p h
    rw [max_eq_left (show 0 ≤ θ - a - θ by linarith)]
    linarith only [low p h, ratio]
  · rintro _ ⟨x, hx, rfl⟩
    exact bound x hx

theorem peak (cv : ConvexOn ℝ (Icc 0 D) P) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p)
    (hd : P D = 0) (ha : 0 < α) (had : α < D) (pos : 0 < P α) :
    IsGreatest (profile P D (P α / α) '' Ioi 0) α := by
  obtain ⟨a, neg, low⟩ := support cv ha had (hd ▸ pos : P D < P α)
  exact peakAt hp hd ⟨ha.le, had.le⟩ (div_nonneg pos.le ha.le)
    (mul_div_cancel₀ (P α) ha.ne').symm neg low

/-- Positive superlevel sets are intervals. -/
theorem between (hd : 0 ≤ D) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p) (zero : P D = 0)
    (hb : 0 < β) (hu : 0 < u) (ux : u ≤ x) (xv : x ≤ v)
    (lo : β ≤ profile P D θ u) (hi : β ≤ profile P D θ v) :
    β ≤ profile P D θ x := by
  have hx := hu.trans_le ux
  have h₁ := (leProfile hd hp hu).mp lo
  have h₂ := (leProfile hd hp (hx.trans_le xv)).mp hi
  have tu : θ ≤ u := by
    by_contra! h
    have l := h₁ D ⟨hd, le_rfl⟩
    rw [max_eq_right (sub_nonpos.mpr h.le), zero, mul_zero, add_zero] at l
    exact (mul_pos hb hu).not_ge l
  apply (leProfile hd hp hx).mpr
  intro p h
  rw [max_eq_left (sub_nonneg.mpr (tu.trans ux))]
  rcases le_total p β with le|le
  · have l := h₂ p h
    rw [max_eq_left (sub_nonneg.mpr (tu.trans (ux.trans xv)))] at l
    linarith only [l, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr xv)]
  · have l := h₁ p h
    rw [max_eq_left (sub_nonneg.mpr tu)] at l
    linarith only [l, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ux)]

/-- Two consecutive scales with depth ratio v/u meet at height β. -/
theorem interiorJoin (hd : 0 ≤ D) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p) (zero : P D = 0)
    (hb : 0 < β) (hu : 0 < u) (uv : u ≤ v)
    (lo : profile P D θ u = β) (hi : profile P D θ v = β) :
    IsLeast ((fun x => max (profile P D θ x) (profile P D θ (x * u / v))) ''
      Icc u (v * v / u)) β := by
  have hv := hu.trans_le uv
  constructor
  · have right : v ≤ v * v / u := by
      rw [le_div_iff₀ hu]
      exact mul_le_mul_of_nonneg_left uv hv.le
    refine ⟨v, ⟨uv, right⟩, ?_⟩
    simp [hi, lo, mul_div_cancel_left₀ _ hv.ne']
  · rintro _ ⟨x, ⟨ux, xr⟩, rfl⟩
    rcases le_total x v with h|h
    · exact le_max_of_le_left (between hd hp zero hb hu ux h lo.ge hi.ge)
    · apply le_max_of_le_right
      apply between hd hp zero hb hu _ _ lo.ge hi.ge
      · rw [le_div_iff₀ hv, mul_comm u]
        exact mul_le_mul_of_nonneg_right h hu.le
      · rw [div_le_iff₀ hv]
        exact (le_div_iff₀ hu).mp xr

theorem zeroAntitone (hd : 0 ≤ D) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p) :
    AntitoneOn (profile P D 0) (Ioi 0) := by
  intro x hx y hy xy
  change 0 < x at hx
  change 0 < y at hy
  apply (leProfile hd hp hx).mpr
  intro p h
  have l := (leProfile (θ := 0) hd hp hy).mp le_rfl p h
  rw [sub_zero, max_eq_left hy.le] at l
  rw [sub_zero, max_eq_left hx.le]
  rcases le_total (profile P D 0 y) p with le|le
  · exact (mul_le_mul_of_nonneg_right le hx.le).trans (le_add_of_nonneg_right (hp p h))
  · linarith only [l, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr xy)]

def ramp (D A x : ℝ) : ℝ := D * max (x - A) 0 / x

/-- At the pressure zero the new block has unbounded relative depth.
The rising ramp meets the old decreasing profile at v. -/
theorem endpointJoin (hd : 0 < D) (hp : ∀ p ∈ Icc 0 D, 0 ≤ P p)
    (hb : 0 ≤ β) (bd : β ≤ D) (hv : 0 < v) (hi : profile P D 0 v = β) :
    IsLeast ((fun x => max (profile P D 0 x) (ramp D (v * (1 - β / D)) x)) ''
      Ioi 0) β := by
  have eq : D * (v - v * (1 - β / D)) = β * v := by
    field_simp
    ring
  constructor
  · refine ⟨v, hv, ?_⟩
    have pos : 0 ≤ v - v * (1 - β / D) := by
      rw [show v - v * (1 - β / D) = v * (β / D) by ring]
      positivity
    dsimp only [ramp]
    rw [hi, max_eq_left pos, eq, mul_div_cancel_right₀ _ hv.ne', max_self]
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x v with h|h
    · exact le_max_of_le_left (hi.ge.trans (zeroAntitone hd.le hp hx hv h))
    · apply le_max_of_le_right
      apply (le_div_iff₀ (show 0 < x from hx)).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)
      linarith only [eq, mul_nonneg (sub_nonneg.mpr bd) (sub_nonneg.mpr h)]

end RotationFloorSpectrum
