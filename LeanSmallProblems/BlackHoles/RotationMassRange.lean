module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # From positive radial response to the exact open mass range -/
@[expose] public section
noncomputable section
namespace RotationMassRange
open Set Filter Topology
open scoped RealInnerProductSpace

variable {M D : ℝ → ℝ}

theorem defect (hm : ∀ h > 0, HasDerivAt M (D h) h)
    (hp : ∀ h > 0, 0 < M h) (hd : ∀ h > 0, h / M h ≤ D h) :
    MonotoneOn (fun h => M h ^ 2 - h ^ 2) (Ioi 0) := by
  have H (h : ℝ) (hh : 0 < h) :
      HasDerivAt (fun x => M x ^ 2 - x ^ 2) (2 * (M h * D h - h)) h := by
    convert ((hm h hh).pow 2).sub ((hasDerivAt_id' h).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun h hh => (H h hh).continuousAt.continuousWithinAt)
    (fun h hh => (H h (interior_subset hh)).differentiableAt.differentiableWithinAt)
  intro h hh
  have hh' : 0 < h := interior_subset hh
  rw [(H h hh').deriv]
  linarith [(div_le_iff₀ (hp h hh')).mp (hd h hh')]

theorem strict (hm : MonotoneOn (fun h => M h ^ 2 - h ^ 2) (Ioi 0))
    (hp : ∀ h > 0, 0 < M h) : StrictMonoOn M (Ioi 0) := by
  intro x hx y hy h
  have hxy := hm hx hy h.le
  change 0 < x at hx
  change 0 < y at hy
  by_contra! hn
  nlinarith [hp y hy]

theorem gap {m : ℝ} (hm : MonotoneOn (fun h => M h ^ 2 - h ^ 2) (Ioi 0))
    (hl : Tendsto M (𝓝[>] 0) (𝓝 m)) {h : ℝ} (hh : 0 < h) :
    m ^ 2 + h ^ 2 ≤ M h ^ 2 := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : m ^ 2 - 0 ^ 2 ≤ M h ^ 2 - h ^ 2 := by
    apply le_of_tendsto ((hl.pow 2).sub (hid.pow 2))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
      with x hx hx'
    exact hm hx hh (le_of_lt hx')
  linarith

theorem mass_iff {m : ℝ} (hm : MonotoneOn (fun h => M h ^ 2 - h ^ 2) (Ioi 0))
    (hc : ContinuousOn M (Ioi 0)) (hp : ∀ h > 0, h ≤ M h)
    (hl : Tendsto M (𝓝[>] 0) (𝓝 m)) (target : ℝ) :
    (∃! h : ℝ, 0 < h ∧ M h = target) ↔ m < target := by
  have hpos : ∀ h > 0, 0 < M h := fun h hh => hh.trans_le (hp h hh)
  have hs := strict hm hpos
  constructor
  · rintro ⟨h, ⟨hh, he⟩, _⟩
    rw [← he]
    have hb := gap hm hl hh
    by_contra! hn
    nlinarith [hpos h hh]
  intro ht
  obtain ⟨x, hx, hx'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    (hl.eventually (gt_mem_nhds ht))).exists
  change 0 < x at hx
  change M x < target at hx'
  have hxt : x < target := (hp x hx).trans_lt hx'
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hxt.le
    (hc.mono (fun _ hz => hx.trans_le hz.1))
    (show target ∈ Icc (M x) (M target) from ⟨hx'.le, hp target (hx.trans hxt)⟩)
  have hpy := hx.trans_le hy.1
  exact ⟨y, ⟨hpy, he⟩, fun z hz => hs.injOn hz.1 hpy (hz.2.trans he.symm)⟩

theorem wronskian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q p a b : ℝ → V} {y : ℝ} {f c : V}
    (hq : HasDerivAt q (p y) y) (hp : HasDerivAt p f y)
    (ha : HasDerivAt a (b y) y) (hb : HasDerivAt b c y)
    (hs : ⟪q y, c⟫ = ⟪f, a y⟫) :
    HasDerivAt (fun t => ⟪q t, b t⟫ - ⟪p t, a t⟫) 0 y := by
  convert (hq.inner ℝ hb).sub (hp.inner ℝ ha) using 1
  rw [hs]
  ring

theorem horizon {h d c : ℝ} (hh : 0 < h) (hw : 2 * d = 2 + h * c) :
    1 / h + c / 2 = d / h ∧ -c - 2 / h = -2 * d / h := by
  constructor <;> field_simp <;> linarith

end RotationMassRange
