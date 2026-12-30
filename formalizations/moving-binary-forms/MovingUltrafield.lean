module

public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Construction of evaluation maps and the linear height-growth premise
of J for any finitely-generated subfield of a varying ultraproduct.
This uses the actual upstream ultraproduct machinery, not a new axiom. -/
@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

open Filter OAI.NumberTheory.Transcendence.Arith

theorem rep_isEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (φ : K →+* Ultrafield u F) :
    ArithmeticJacobian.IsEval u (fun x => Ultrafield.rep (φ x)) := by
  constructor
  · apply Ultrafield.mk_eq_zero.mp
    rw [Ultrafield.mk_rep, map_zero]
  · have h : Ultrafield.mk (u := u) (Ultrafield.rep (φ 1)) = Ultrafield.mk (u := u) (1 : ∀ i, F i) := by
      simp
    exact Ultrafield.mk_eq_mk.mp h
  · intro x y
    have h : Ultrafield.mk (u := u) (Ultrafield.rep (φ (x+y))) =
        Ultrafield.mk (u := u) (Ultrafield.rep (φ x) + Ultrafield.rep (φ y)) := by
      rw [Ultrafield.mk_rep, map_add, map_add, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact Ultrafield.mk_eq_mk.mp h
  · intro x y
    have h : Ultrafield.mk (u := u) (Ultrafield.rep (φ (x*y))) =
        Ultrafield.mk (u := u) (Ultrafield.rep (φ x) * Ultrafield.rep (φ y)) := by
      rw [Ultrafield.mk_rep, map_mul, map_mul, Ultrafield.mk_rep, Ultrafield.mk_rep]
    exact Ultrafield.mk_eq_mk.mp h

theorem rep_height_of_adjoin {ι : Type} {u : Ultrafilter ι}
    {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {H : ι → ℝ} (h : Tendsto H u atTop) (S : Set (Ultrafield u F))
    (hs : ∀ s ∈ S, ∃ C, ∀ᶠ i in u, height (Ultrafield.rep s i) ≤ C * H i)
    (x : IntermediateField.adjoin ℚ S) :
    ∃ C, ∀ᶠ i in u, height (Ultrafield.rep (x : Ultrafield u F) i) ≤ C * H i := by
  let B := Ultrafield.bddHeight (F := F) h
  have hq (q : ℚ) : algebraMap ℚ (Ultrafield u F) q ∈ B := by
    change (q : Ultrafield u F) ∈ B
    rw [← map_ratCast B.subtype]
    exact (q : B).property
  have hSB : S ⊆ B := fun s hs' => Ultrafield.mem_bddHeight.mpr (hs s hs')
  have hle : IntermediateField.adjoin ℚ S ≤ B.toIntermediateField hq :=
    IntermediateField.adjoin_le_iff.mpr hSB
  exact Ultrafield.mem_bddHeight.mp (hle x.property)

#print axioms rep_isEval
#print axioms rep_height_of_adjoin

end OAI.NumberTheory.Vojta.Geometry
