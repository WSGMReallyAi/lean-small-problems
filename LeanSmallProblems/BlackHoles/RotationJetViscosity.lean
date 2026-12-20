module
public import LeanSmallProblems.BlackHoles.RotationFixedValue

/-! # Test function viscosity inequalities and recovery of all minimizing slopes -/
@[expose] public section
noncomputable section
namespace RotationJetViscosity
open Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Upper (w : E → ℝ) (x g : E) : Prop :=
  ∃ ψ : E → ℝ, HasFDerivAt ψ (innerSL ℝ g) x ∧ IsLocalMax (w - ψ) x

def Lower (w : E → ℝ) (x g : E) : Prop :=
  ∃ ψ : E → ℝ, HasFDerivAt ψ (innerSL ℝ g) x ∧ IsLocalMin (w - ψ) x

def Solves (w φ : E → ℝ) : Prop :=
  Continuous w ∧ ∀ x g : E, (Upper w x g → w x ^ 2 + 4 * ‖g‖ ^ 2 ≤ 4 * φ x) ∧
    (Lower w x g → 4 * φ x ≤ w x ^ 2 + 4 * ‖g‖ ^ 2)

/-- Right directional derivatives are the lower envelope of the minimizing slopes.
The set contains scalar slopes, i.e. minus one half of scalar initial momenta. -/
structure Envelope (w φ : E → ℝ) (x : E) (P : Set E) : Prop where
  shell : ∀ p ∈ P, w x ^ 2 + 4 * ‖p‖ ^ 2 = 4 * φ x
  active : ∀ v : E, ∃ p ∈ P, (∀ q ∈ P, ⟪p,v⟫ ≤ ⟪q,v⟫) ∧
    HasDerivWithinAt (fun t : ℝ => w (x + t • v)) ⟪p,v⟫ (Ioi 0) 0

theorem compare {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivWithinAt f a (Ioi 0) 0) (hg : HasDerivWithinAt g b (Ioi 0) 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t - f 0 ≤ g t - g 0) : a ≤ b := by
  have hn : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
  apply le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hf)
    ((hasDerivWithinAt_iff_tendsto_slope' hn).mp hg)
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right ht (sub_nonneg.mpr (le_of_lt ht'))

theorem along {ψ : E → ℝ} {x g : E} (hψ : HasFDerivAt ψ (innerSL ℝ g) x)
    (v : E) : HasDerivAt (fun t : ℝ => ψ (x + t • v)) ⟪g,v⟫ 0 := by
  have hr : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have he : HasFDerivAt ψ (innerSL ℝ g) (x + (0 : ℝ) • v) := by simpa
  exact he.comp_hasDerivAt 0 hr

variable {w φ : E → ℝ} {x g : E} {P : Set E}

theorem upper_witness (h : Envelope w φ x P) (hu : Upper w x g) :
    ∃ p ∈ P, ‖g‖ ^ 2 ≤ ⟪p,g⟫ := by
  obtain ⟨ψ,hψ,hl⟩ := hu
  obtain ⟨p,hp,_,hd⟩ := h.active (-g)
  have hr : ContinuousAt (fun t : ℝ => x + t • (-g)) 0 := by fun_prop
  have hl' : ∀ᶠ z in 𝓝 (x + (0 : ℝ) • (-g)), w z - ψ z ≤ w x - ψ x := by
    simpa using (show ∀ᶠ z in 𝓝 x, w z - ψ z ≤ w x - ψ x from hl)
  have he := compare hd (along hψ (-g)).hasDerivWithinAt (by
    filter_upwards [(hr.eventually hl').filter_mono nhdsWithin_le_nhds] with t ht
    simp only [zero_smul, add_zero]
    linarith)
  simp only [inner_neg_right, real_inner_self_eq_norm_sq] at he
  exact ⟨p,hp,by linarith⟩

theorem lower_unique (h : Envelope w φ x P) (hl : Lower w x g) :
    ∀ p ∈ P, g = p := by
  obtain ⟨ψ,hψ,hm⟩ := hl
  intro p hp
  let v := g - p
  obtain ⟨q,_,hq,hd⟩ := h.active v
  have hr : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
  have hl' : ∀ᶠ z in 𝓝 (x + (0 : ℝ) • v), w x - ψ x ≤ w z - ψ z := by
    simpa using (show ∀ᶠ z in 𝓝 x, w x - ψ x ≤ w z - ψ z from hm)
  have he := compare (along hψ v).hasDerivWithinAt hd (by
    filter_upwards [(hr.eventually hl').filter_mono nhdsWithin_le_nhds] with t ht
    simp only [zero_smul, add_zero]
    linarith)
  have hn : ⟪v,v⟫ ≤ 0 := by
    change ⟪g - p, v⟫ ≤ 0
    rw [inner_sub_left]
    exact sub_nonpos.mpr (he.trans (hq p hp))
  rw [real_inner_self_eq_norm_sq] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖v‖ = 0 by nlinarith))

theorem subsolution (h : Envelope w φ x P) (hu : Upper w x g) :
    w x ^ 2 + 4 * ‖g‖ ^ 2 ≤ 4 * φ x := by
  obtain ⟨p,hp,ht⟩ := upper_witness h hu
  have hn := sq_nonneg ‖p-g‖
  rw [norm_sub_sq_real] at hn
  linarith [h.shell p hp]

theorem lower_equality (h : Envelope w φ x P) (hl : Lower w x g) :
    w x ^ 2 + 4 * ‖g‖ ^ 2 = 4 * φ x := by
  obtain ⟨p,hp,_⟩ := h.active 0
  exact h.shell g ((lower_unique h hl p hp).symm ▸ hp)

theorem viscosity (hw : Continuous w) (sets : E → Set E)
    (h : ∀ y, Envelope w φ y (sets y)) : Solves w φ := by
  exact ⟨hw, fun y _ => ⟨subsolution (h y), fun hl => (lower_equality (h y) hl).ge⟩⟩

theorem recover (h : Envelope w φ x P) (ht : ∀ p ∈ P, Upper w x p) :
    g ∈ P ↔ Upper w x g ∧ w x ^ 2 + 4 * ‖g‖ ^ 2 = 4 * φ x := by
  refine ⟨fun hg => ⟨ht g hg,h.shell g hg⟩, ?_⟩
  rintro ⟨hu,he⟩
  obtain ⟨p,hp,hm⟩ := upper_witness h hu
  have hz : ‖p-g‖ ^ 2 = 0 := by
    have hn := sq_nonneg ‖p-g‖
    rw [norm_sub_sq_real] at hn ⊢
    linarith [h.shell p hp]
  have heq : p = g := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  exact heq ▸ hp

end RotationJetViscosity
