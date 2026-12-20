module

public import LeanSmallProblems.CHSH.SpinFullBell
public import LeanSmallProblems.CHSH.SpinError

/-! # Exact uniform error in arbitrary direction spaces -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Spin UniformSpace

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L I : Type*} {o : L → I} {a : L → E} {t : L → ℝ} {δ : ℝ}

abbrev embed (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗᵢ[ℝ] Completion E := Completion.toComplₗᵢ

lemma Near.restrict (h : Near δ o a t) {J : Type*} (f : J → L) :
    Near δ (o ∘ f) (a ∘ f) (t ∘ f) := by
  obtain ⟨_, ⟨H, g, sp, s, ⟨k, hk⟩, rfl⟩, err⟩ := h
  let q : Strategy E H (o ∘ f) :=
    ⟨s.A, s.B ∘ f, s.w, s.unit, s.ha, fun j => s.hb (f j),
      fun j => s.ab (f j), fun j l => s.bc (f j) (f l)⟩
  exact ⟨_, ⟨H, g, sp, q, ⟨k, fun j => hk (f j)⟩, rfl⟩, fun j => err (f j)⟩

lemma finite_center [Finite L] (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    (h : Near δ o a t) :
    Cap.Fits o (embed E ∘ a) (fun j => cut δ (t j) ^ 2) := by
  let V := Submodule.span ℝ (Set.range a)
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  have mem (j) : a j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨k, r, hr, fit⟩ := (near_iff unit hd V mem).mp h
  refine ⟨k, embed E r, by rw [LinearIsometry.norm_map]; exact hr, fun j => ?_⟩
  rw [Function.comp_apply, LinearIsometry.inner_map_map, LinearIsometry.norm_map]
  exact fit j

lemma realize_center (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    (h : Cap.Fits o (embed E ∘ a) (fun j => cut δ (t j) ^ 2)) :
    Near δ o a t := by
  obtain ⟨H, g, sp, ⟨s⟩⟩ := Limit.fullBell (Completion E)
  choose y err eq using fun j => restore hd (t j)
  have hu (j) : ⟪embed E (a j), embed E (a j)⟫ = 1 := by
    rw [LinearIsometry.inner_map_map, unit]
  obtain ⟨q, one, val⟩ := s.realize (n := embed E ∘ a) (o := o) (t := y) hu
    (by simpa only [eq] using h)
  exact ⟨y, ⟨H, g, sp, q.pull (embed E), one, val⟩, err⟩

theorem uniform_iff (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ) :
    Near δ o a t ↔ Cap.Fits o (embed E ∘ a) (fun j => cut δ (t j) ^ 2) := by
  refine ⟨fun h => ?_, realize_center unit hd⟩
  apply Cap.glue
  intro F
  exact finite_center (a := a ∘ (Subtype.val : F → L)) (fun j => unit j) hd
    (h.restrict Subtype.val)

theorem finite_iff (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ) :
    Near δ o a t ↔ ∀ F : Finset L, Near δ (fun j : F => o j)
      (fun j => a j) (fun j => t j) := by
  refine ⟨fun h F => h.restrict Subtype.val, fun h => realize_center unit hd ?_⟩
  apply Cap.glue
  intro F
  exact finite_center (fun j : F => unit j) hd (h F)

theorem weighted_uniform_iff [DecidableEq I] (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    {z : Completion E} (hz : ‖z‖ = 1) (cap : ∀ j, 1 / 2 ≤ ⟪embed E (a j), z⟫ ^ 2) :
    Near δ o a t ↔ ∀ F : Finset L, Cap.Tests (fun j : F => o j)
      (fun j => embed E (a j)) (fun j => cut δ (t j)) := by
  rw [uniform_iff unit hd, Cap.fits_iff]
  exact Cap.all_iff _ _ _ (fun j => by rw [Function.comp_apply,
    LinearIsometry.inner_map_map, unit]) hz cap

open Filter Topology

lemma Near.mono {d : ℝ} (h : Near δ o a t) (le : δ ≤ d) : Near d o a t := by
  obtain ⟨y, q, err⟩ := h
  exact ⟨y, q, fun i => (err i).trans le⟩

/-- Closure from the right. A single application of compactness chooses
the same receiver and vector for all strictly larger tolerances. -/
theorem closed (unit : ∀ j, ⟪a j, a j⟫ = 1) (hd : 0 ≤ δ)
    (h : ∀ d > δ, Near d o a t) : Near δ o a t := by
  let D := L × Set.Ioi δ
  let b : D → E := fun i => a i.1
  let w : D → ℝ := fun i => cut i.2.val (t i.1) ^ 2
  have fit : Cap.Fits (o ∘ Prod.fst) (embed E ∘ b) w := by
    apply Cap.glue
    intro F
    by_cases ne : F.Nonempty
    · obtain ⟨i, _, low⟩ := F.exists_min_image (fun j => j.2.val) ne
      obtain ⟨k, r, hr, g⟩ := (uniform_iff unit (hd.trans i.2.property.le)).mp
        (h i.2.val i.2.property)
      refine ⟨k, r, hr, fun j => le_trans ?_ (g j.val.1)⟩
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max
        (sub_le_sub_left (low j.val j.property) _) le_rfl) 2
    exact ⟨OnePoint.infty, 0, by simp, fun j => (ne ⟨j.val, j.property⟩).elim⟩
  obtain ⟨k, r, hr, g⟩ := fit
  refine realize_center unit hd ⟨k, r, hr, fun j => ?_⟩
  have c : Continuous (fun d : ℝ => cut d (t j) ^ 2) := by unfold cut; fun_prop
  apply le_of_tendsto (c.continuousWithinAt (s := Set.Ioi δ) (x := δ)).tendsto
  filter_upwards [self_mem_nhdsWithin] with d hd'
  exact g (j, ⟨d, hd'⟩)

lemma near_one (unit : ∀ j, ⟪a j, a j⟫ = 1) (bound : ∀ j, |t j| ≤ 1) :
    Near 1 o a t := by
  apply realize_center unit zero_le_one
  refine ⟨OnePoint.infty, 0, by simp, fun j => ?_⟩
  simp only [cut, max_eq_right (sub_nonpos.mpr (bound j)), inner_zero_right, norm_zero]
  have := Cap.flag_pos (OnePoint.infty : OnePoint I) (o j)
  simpa using this

lemma minimum {P : ℝ → Prop} (one : P 1) (mono : ∀ d e, P d → d ≤ e → P e)
    (cl : ∀ d, 0 ≤ d → (∀ e > d, P e) → P d) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1, IsLeast {e | 0 ≤ e ∧ P e} d := by
  let S := {e | 0 ≤ e ∧ P e}
  have h : (1 : ℝ) ∈ S := ⟨zero_le_one, one⟩
  have ne : S.Nonempty := ⟨1, h⟩
  have lb : 0 ∈ lowerBounds S := fun _ he => he.1
  have le : 0 ≤ sInf S := le_csInf ne lb
  have low (b) (hb : b ∈ S) : sInf S ≤ b := csInf_le ⟨0, lb⟩ hb
  refine ⟨sInf S, ⟨le, low _ h⟩, ⟨le, cl _ le ?_⟩, fun _ he => low _ he⟩
  intro e he
  obtain ⟨b, hb, lt⟩ := exists_lt_of_csInf_lt ne he
  exact mono b e hb.2 lt.le

theorem optimum (unit : ∀ j, ⟪a j, a j⟫ = 1) (bound : ∀ j, |t j| ≤ 1) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1, IsLeast {e | 0 ≤ e ∧ Near e o a t} d :=
  minimum (near_one unit bound) (fun _ _ h le => h.mono le) (fun _ => closed unit)

universe v l i
variable {J : Type*} {n : J → E}

def Guarantee (n : J → E) (δ : ℝ) : Prop :=
  ∀ (L : Type l) (I : Type i) (f : L → J) (o : L → I) (t : L → ℝ),
    Spin.Feasible.{v} o (n ∘ f) t → Near δ o (n ∘ f) t

theorem universal_optimum (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    ∃ d ∈ Set.Icc (0 : ℝ) 1, IsLeast {e | 0 ≤ e ∧ Guarantee.{u, v, l, i} n e} d := by
  apply minimum
  · rintro L I f o t ⟨H, g, sp, s, rfl⟩
    exact near_one (fun j => unit (f j)) (s.abs_entry (fun j => unit (f j)))
  · intro d e h le L I f o t ht
    exact (h L I f o t ht).mono le
  · intro d hd h L I f o t ht
    exact closed (fun j => unit (f j)) hd (fun e he => h e he L I f o t ht)

theorem zero_iff (unit : ∀ j, ‖n j‖ = 1) :
    Guarantee.{u, max u v, l, i} n 0 ↔ Paper.Region n := by
  rw [← Paper.universal_iff.{u, v, u, l, i} unit]
  constructor
  · intro h L I f o t ht
    obtain ⟨y, hy, e⟩ := h L I f o t (Paper.feasible_iff.mp ht)
    have eq : t = y := funext fun j => sub_eq_zero.mp (abs_nonpos_iff.mp (e j))
    rw [eq]
    exact Paper.compressed_iff.mpr hy
  · intro h L I f o t ht
    exact ⟨t, Paper.compressed_iff.mp (h L I f o t (Paper.feasible_iff.mpr ht)), by simp⟩

end CHSH.Quantum.Error
