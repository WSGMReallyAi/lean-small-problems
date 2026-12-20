module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two tests for hidden neighbours in the matching argument of hom-rays.md. -/
@[expose] public section

namespace HomAugment
open Function Finset
variable {L R I : Type}

private theorem replaceInj [DecidableEq I] (f : I → L) (hf : Injective f)
    (j : I) (z : L) (hz : ∀ i, z ≠ f i) :
    Injective (fun o : Option I => o.elim (f j) (fun i => if i = j then z else f i)) := by
  rintro (_ | i) (_ | k) h
  · rfl
  · by_cases hk : k = j
    · exact False.elim (hz j (by simpa [hk] using h.symm))
    · exact False.elim (hk (hf (by simpa [hk] using h.symm)))
  · by_cases hi : i = j
    · exact False.elim (hz j (by simpa [hi] using h))
    · exact False.elim (hi (hf (by simpa [hi] using h)))
  · by_cases hi : i = j <;> by_cases hk : k = j
    · rw [hi,hk]
    · exact False.elim (hz k (by simpa [hi,hk] using h))
    · exact False.elim (hz i (by simpa [hi,hk] using h.symm))
    · exact congrArg some (hf (by simpa [hi,hk] using h))

/-- The matching is in the graph left after deleting the distinguished vertices.
If a free left vertex touches matched column j, its mate has no free neighbour. -/
theorem noHidden [Fintype I] (edge : L → R → Prop)
    (f : I → L) (g : I → R) (hf : Injective f) (hg : Injective g)
    (valid : ∀ i, edge (f i) (g i))
    (maximum : ∀ (J : Type) [Fintype J] (a : J → L) (b : J → R),
      Injective a → Injective b → (∀ j, edge (a j) (b j)) → Fintype.card J ≤ Fintype.card I)
    (j : I) (x : L) (free : ∀ i, x ≠ f i) (touch : edge x (g j))
    (y : R) (unused : ∀ i, y ≠ g i) : ¬ edge (f j) y := by
  classical
  intro adj
  let a := fun o : Option I => o.elim (f j) (fun i => if i = j then x else f i)
  let b := fun o : Option I => o.elim y g
  have bi : Injective b := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact False.elim (unused k h)
    · exact False.elim (unused i h.symm)
    · exact congrArg some (hg h)
  have ok : ∀ o, edge (a o) (b o) := by
    rintro (_ | i)
    · exact adj
    · by_cases hi : i = j
      · simpa [a,b,hi] using touch
      · simpa [a,b,hi] using valid i
  have h := maximum _ a b (replaceInj f hf j x free) bi ok
  rw [Fintype.card_option] at h
  omega

/-- For a distinguished vertex use the recorded full degree instead. -/
theorem degreeTest {V : Type*} [Fintype V] (A : Finset V) (m : V → ℕ) :
    (∑ v ∈ A, m v) = ∑ v, m v ↔ ∀ v, v ∉ A → m v = 0 := by
  classical
  constructor
  · intro eq v hv
    have h := sum_add_sum_compl A m
    rw [← eq] at h
    have hz : ∑ w ∈ Aᶜ, m w = 0 := by omega
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
      (mem_compl.mpr hv)).trans_eq hz)
  · intro h
    exact sum_subset (subset_univ _) (fun i _ hi => h i hi)

end HomAugment
