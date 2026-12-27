module
public import LeanSmallProblems.HomPolynomials.Residual
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Subtract a common background and read signed cells

Both strips and the residual use the same aggregations. When the target
hits distinct cells with a maximal number of edges, every other lift is
forced to be a weight-preserving bijection even with negative entries. -/
@[expose] public section
namespace HomRead
open Matrix Finset
section Background
variable {I J L R M N : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype R]

theorem inner (B : Matrix I J ℚ) : ∃ Z : Matrix J I ℚ, B * Z * B = B := by
  classical
  let f := Matrix.toLin' B
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let h := f.range.subtype.leftInverse
  refine ⟨Matrix.toLin'.symm (g.comp h), ?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul, toLin'_mul, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  have hx : h (f x) = f.rangeRestrict x :=
    LinearMap.leftInverse_apply_of_inj f.range.ker_subtype (f.rangeRestrict x)
  change f (g (h (f x))) = f x
  rw [hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

omit [Fintype L] [Fintype R] in
theorem strip (B : Matrix I J ℚ) :
    ∃ Z : Matrix J I ℚ, ∀ (S : Matrix L I ℚ) (T : Matrix J R ℚ),
      S * B * Z * (B * T) = S * B * T := by
  obtain ⟨Z,h⟩ := inner B
  refine ⟨Z, fun S T => ?_⟩
  calc
    _ = S * (B * Z * B) * T := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

theorem decode (B : Matrix I J ℚ) :
    ∃ Z : Matrix J I ℚ, ∀ (S : Matrix L I ℚ) (T : Matrix J R ℚ)
      (A : Matrix L R ℚ) (U : Matrix M L ℚ) (W : Matrix N R ℚ),
      U * (A - S * B * T) * Wᵀ =
        U * A * Wᵀ - (U * (S * B)) * Z * (B * T * Wᵀ) := by
  obtain ⟨Z,h⟩ := strip (L := L) (R := R) B
  refine ⟨Z, fun S T A U W => ?_⟩
  rw [← h S T]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end Background
section Read
variable {I J B C K : Type*} [Fintype I] [Fintype J] [DecidableEq B]
  [AddCommMonoid K]

def cell (f : I → B) (w : I → K) (b : B) := ∑ i with f i = b, w i

theorem one (f : I → B) (w : I → K) (hf : Function.Injective f) (i : I) :
    cell f w (f i) = w i := by
  unfold cell
  apply sum_eq_single_of_mem (s := univ.filter (fun j => f j = f i)) i
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  intro j hj h
  exact (h (hf (mem_filter.mp hj).2)).elim

theorem hit (f : I → B) (g : J → B) (w : I → K) (z : J → K)
    (hf : Function.Injective f) (nz : ∀ i, w i ≠ 0) (eq : cell f w = cell g z) :
    univ.image f ⊆ univ.image g := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  by_contra absent
  apply nz i
  rw [← one f w hf i,eq]
  exact sum_eq_zero fun j hj =>
    (absent (mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩)).elim

theorem faithful (f : I → B) (g : J → B) (w : I → K) (z : J → K)
    (hf : Function.Injective f) (nz : ∀ i, w i ≠ 0) (eq : cell f w = cell g z)
    (bound : Fintype.card J ≤ Fintype.card I) :
    ∃ e : I ≃ J, (∀ i, g (e i) = f i) ∧ (∀ i, z (e i) = w i) := by
  have h := hit f g w z hf nz eq
  have c : (univ.image g).card ≤ (univ.image f).card := by
    rw [card_image_of_injective _ hf, card_univ]
    exact card_image_le.trans (by simpa using bound)
  have images := eq_of_subset_of_card_le h c
  have hg : Function.Injective g := by
    have t : (univ.image g).card = (univ : Finset J).card := by
      apply le_antisymm card_image_le
      rw [← images,card_image_of_injective _ hf,card_univ,card_univ]
      exact bound
    exact fun _ _ e => injOn_of_card_image_eq t (mem_univ _) (mem_univ _) e
  have chooseJ (i : I) : ∃ j, g j = f i := by
    obtain ⟨j,_,e⟩ := mem_image.mp (h (mem_image_of_mem f (mem_univ i)))
    exact ⟨j,e⟩
  choose a ha using chooseJ
  have bij : Function.Bijective a := by
    constructor
    · intro i j e
      apply hf
      rw [← ha i,← ha j,e]
    · intro j
      have hm : g j ∈ univ.image f := by rw [images]; exact mem_image_of_mem g (mem_univ j)
      obtain ⟨i,_,e⟩ := mem_image.mp hm
      exact ⟨i,hg ((ha i).trans e)⟩
  refine ⟨Equiv.ofBijective a bij,ha,?_⟩
  intro i
  change z (a i) = w i
  rw [← one g z hg (a i),ha,← eq,one f w hf]

omit [DecidableEq B] in
theorem refine_cell [DecidableEq C] (g : J → B) (z : J → K)
    (hg : Function.Injective g) (fine : J → C) (forget : C → B)
    (proj : ∀ j, forget (fine j) = g j) (j : J) (c : C) (hc : forget c = g j) :
    cell fine z c = if fine j = c then z j else 0 := by
  unfold cell
  rw [sum_filter]
  apply sum_eq_single_of_mem j (mem_univ _)
  intro k _ ne
  exact ite_eq_right fun e => ne (hg (by rw [← proj k,e,hc]))

end Read
end HomRead
