module
public import LeanSmallProblems.BlackHoles.RotationBridge
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Isolated exceptional parameters along balanced rays

An analytic family of index-zero Fredholm operators can be bordered
locally by finitely many rows and columns. We take such local borderings
as input and prove the reduction to isolated zeros, without postulating
one global determinant or a uniform bound on kernel dimensions.
-/
@[expose] public section
noncomputable section
namespace RotationExceptions
open Set Filter Topology RotationBridge RotationConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Good (A : X →L[ℝ] Y) := ∀ x, A x = 0 → x = 0

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Block (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The lower right block of the inverse of [A U; V 0]. -/
def Border {n : ℕ} (A : X →L[ℝ] Y) (D : Block n) : Prop :=
  ∃ (U : Coord n →L[ℝ] Y) (V : X →L[ℝ] Coord n)
    (L : (X × Coord n) ≃L[ℝ] (Y × Coord n)),
    (∀ x b, L (x, b) = (A x + U b, V x)) ∧
    (∀ c, (L.symm (0, c)).2 = D.mulVec c)

theorem border_iff {n : ℕ} {A : X →L[ℝ] Y} {D : Block n}
    (h : Border A D) : Good A ↔ D.det ≠ 0 := by
  obtain ⟨U, V, L, hL, hD⟩ := h
  constructor
  · intro hg hz
    obtain ⟨c, hc, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    let x := (L.symm (0, c)).1
    have he : (x, (0 : Coord n)) = L.symm (0, c) :=
      Prod.ext rfl ((hD c).trans hd).symm
    have he' : (A x, V x) = (0, c) := by
      have hh := congrArg L he
      rw [L.apply_symm_apply, hL, map_zero, add_zero] at hh
      exact hh
    have hx : x = 0 := hg x (congrArg Prod.fst he')
    have hv : V x = c := congrArg Prod.snd he'
    exact hc (by rw [← hv, hx, map_zero])
  · intro hd x hx
    have he : L.symm (0, V x) = (x, 0) := by
      apply L.injective
      rw [L.apply_symm_apply, hL, hx, map_zero, add_zero]
    have hz : V x = 0 := by
      by_contra hn
      apply hd
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨V x, hn, (hD _).symm.trans
        (congrArg Prod.snd he)⟩
    rw [hz, show ((0 : Y), (0 : Coord n)) = 0 from rfl, map_zero] at he
    exact (congrArg Prod.fst he).symm

theorem analytic_det {n : ℕ} {D : ℝ → Block n} {a : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun t => D t i j) a) :
    AnalyticAt ℝ (fun t => (D t).det) a := by
  simp only [Matrix.det_apply']
  fun_prop

/-- Local finite-dimensional data on the real line. The size n may
depend on the point, including n = 0 at regular points. -/
def Bordered (A : ℝ → X →L[ℝ] Y) :=
  ∀ a : ℝ, ∃ (n : ℕ) (D : ℝ → Block n),
    (∀ i j, AnalyticAt ℝ (fun t => D t i j) a) ∧
    ∀ᶠ t in 𝓝 a, Border (A t) (D t)

theorem isolated {A : ℝ → X →L[ℝ] Y} (h : Bordered A) (h0 : Good (A 0)) :
    ∀ a : ℝ, ∀ᶠ t in 𝓝[≠] a, Good (A t) := by
  let S := {t : ℝ | Good (A t)}
  have local_good (a : ℝ) (ha : a ∈ closure S) : ∀ᶠ t in 𝓝[≠] a, Good (A t) := by
    obtain ⟨n, D, hd, hb⟩ := h a
    rcases (analytic_det hd).eventually_eq_zero_or_eventually_ne_zero with he | he
    · obtain ⟨t, ht, hz, hbt⟩ := frequently_iff_forall_eventually_exists_and.mp
        (mem_closure_iff_frequently.mp ha) (he.and hb)
      exact ((border_iff hbt).mp ht hz).elim
    · filter_upwards [he, hb.filter_mono nhdsWithin_le_nhds] with t ht hbt
      exact (border_iff hbt).mpr ht
  have ho : IsOpen (closure S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change ∀ᶠ t in 𝓝 a, t ∈ closure S
    filter_upwards [eventually_nhdsWithin_iff.mp (local_good a ha)] with t ht
    by_cases he : t = a
    · exact he.symm ▸ ha
    · exact subset_closure (ht he)
  have hu : closure S = univ :=
    (show IsClopen (closure S) from ⟨isClosed_closure, ho⟩).eq_univ
      ⟨0, subset_closure (show 0 ∈ S from h0)⟩
  exact fun a => local_good a (by rw [hu]; exact mem_univ _)

theorem finite_bad {A : ℝ → X →L[ℝ] Y} (h : Bordered A) (h0 : Good (A 0))
    {K : Set ℝ} (hk : IsCompact K) : {t ∈ K | ¬ Good (A t)}.Finite := by
  by_contra hi
  obtain ⟨a, _, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hk (sep_subset _ _)
  obtain ⟨t, ⟨hne, _, hn⟩, ht⟩ := frequently_iff_forall_eventually_exists_and.mp
    (accPt_iff_frequently.mp ha) (eventually_nhdsWithin_iff.mp (isolated h h0 a))
  exact hn (ht hne)

/-- Away from finitely many exceptional parameters in a compact interval,
invertibility holds in the full profile space, not just along the ray. -/
theorem regular_off_finite [CompleteSpace X] {F : X → Y} (k : ℝ → X)
    (ha : ∀ t, AnalyticAt ℝ F (k t))
    (hc : ∀ t, ∃ T : X ≃L[ℝ] Y, IsCompactOperator
      (T.toContinuousLinearMap - fderiv ℝ F (k t)))
    (h : Bordered (fun t => fderiv ℝ F (k t))) (h0 : Good (fderiv ℝ F (k 0)))
    {K : Set ℝ} (hk : IsCompact K) : {t ∈ K | ¬ Regular F (k t)}.Finite := by
  apply (finite_bad h h0 hk).subset
  rintro t ⟨ht, hn⟩
  refine ⟨ht, ?_⟩
  intro hg
  obtain ⟨T, hT⟩ := hc t
  exact hn ⟨ha t, linear_inverse _ T hT hg⟩

end RotationExceptions
