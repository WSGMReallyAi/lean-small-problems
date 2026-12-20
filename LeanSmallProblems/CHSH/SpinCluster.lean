module

public import LeanSmallProblems.CHSH.SpinFifth

/-! # A coalescing four-axis family, expressed by its Gram data -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Error

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {c : ℝ}

lemma scalar_floor (unit : ∀ i, ⟪n i, n i⟫ = 1) (a : J)
    (low : ∀ i, c ≤ ⟪n i, n a⟫) (hc : c ≤ 1) :
    worst.{u,v,l,i,j} n ≤ 1 - c := by
  refine (worst_optimum unit).2.2 ⟨by linarith, ?_⟩
  rintro K I f o _ ⟨H, g, sp, s, rfl⟩
  apply realize_center (fun j => unit (f j)) (by linarith)
  refine ⟨OnePoint.infty, embed E (n a), by
    rw [LinearIsometry.norm_map, Paper.inner_unit.mp (unit a)], fun j => ?_⟩
  simp only [Function.comp_apply, LinearIsometry.inner_map_map, LinearIsometry.norm_map,
    Paper.inner_unit.mp (unit a), one_pow, sub_self, mul_zero, add_zero]
  have h := s.abs_entry (n := n ∘ f) (fun j => unit (f j)) j
  apply le_trans _ (sq_abs ⟪n (f j), n a⟫).le
  apply pow_le_pow_left₀ (by unfold cut; positivity)
  exact max_le (le_trans (by linarith only [h, low (f j)]) (le_abs_self _)) (abs_nonneg _)

/-- A central axis and three mutually orthogonal transverse displacements.
The two outer axes go to Bob, the centre and last outer axis to Charlie. -/
theorem cluster (unit : ∀ i, ⟪n i, n i⟫ = 1) (a b d f : J)
    (hc : 1 / 2 ≤ c) (lt : c < 1) (low : ∀ i, c ≤ ⟪n i, n a⟫)
    (ab : ⟪n a, n b⟫ = c) (ad : ⟪n a, n d⟫ = c) (af : ⟪n a, n f⟫ = c)
    (bd : ⟪n b, n d⟫ = c ^ 2) (bf : ⟪n b, n f⟫ = c ^ 2) (df : ⟪n d, n f⟫ = c ^ 2) :
    (1 - c ^ 4) ^ 2 * (1 - c ^ 2) ^ 3 ≤ 36700160 * localError n ∧
    worst.{u,v,l,i,j} n ≤ 1 - c := by
  have pos : 0 < 1 - c ^ 2 := by nlinarith
  have sep : 0 < 1 - c ^ 4 := by nlinarith [mul_pos pos (show 0 < 1 + c ^ 2 by positivity)]
  have vol : Tilt.gram4 (n b) (n d) (n a) (n f) = (1 - c ^ 2) ^ 3 := by
    rw [Tilt.swap23, Tilt.swap12]
    simp only [Tilt.gram4, Tilt.gram3, unit, ab, ad, af, bd, bf, df]
    ring
  have opt := local_optimum unit
  refine ⟨local_scaled unit opt.2.1.2 (i := b) (j := d) (k := a) (l := f) sep
    ?_ ?_ ?_ (by positivity) vol.ge opt.1.1, scalar_floor unit a low lt.le⟩
  · rw [bd]; exact le_of_eq (by ring)
  · rwa [af]
  rw [real_inner_comm, ab]
  nlinarith

end CHSH.Quantum.Coherent
