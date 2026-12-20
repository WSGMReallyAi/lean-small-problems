module

public import LeanSmallProblems.FairFlowCost

/-! Pairwise size bounds force Pareto optimality for any number of pairs. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ}

theorem guarded [Finite G] [Finite I] {D : I → PairBlock G k} {X : I × Bool → Set G}
    (p : Partitioned X) (a : I) (z : ∀ g, (D g).z = (D a).z)
    (src : (D a).Source (X (a, true)) (X (a, false)))
    (reg : ∀ g, g ≠ a → (D g).Guard (mass X a) (X (g, true)) (X (g, false))) :
    Efficient (market D) X := by
  classical
  let := Fintype.ofFinite I
  intro Y f le
  have dis := pair_dis f
  have holder {g h : I} (l : (D g).z ∈ Y (g,true) ∨ (D g).z ∈ Y (g,false))
      (r : (D h).z ∈ Y (h,true) ∨ (D h).z ∈ Y (h,false)) : g = h := by
    rw [z g] at l
    rw [z h] at r
    rcases l with u|u <;> rcases r with v|v <;> exact congrArg Prod.fst (f u v)
  have one := (D a).source_cost src (dis a) (le (a, true)) (le (a, false))
  have many (g : I) (h : g ≠ a) :=
    reg g h (dis g) (le (g, true)) (le (g, false))
  have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x)
  have cap : ∑ g, mass Y g ≤ ∑ g, mass X g := by
    rw [total p.1,total f,full]
    exact ncard_le_ncard (subset_univ _)
  have regular (g : I) (h : g ≠ a) :
      mass X g ≤ mass Y g ∧ (mass X g = mass Y g →
        (D g).Same (X (g, true)) (X (g, false)) (Y (g, true)) (Y (g, false))) := by
    apply (many g h).resolve_left
    rintro ⟨token,c⟩
    change mass X a + mass X g < 4*k+3 + mass Y g at c
    have no : (D a).z ∉ Y (a,true) :=
      fun t ↦ h (holder token (.inl t))
    have big : 4 * k + 3 ≤ mass Y a :=
      (D a).source_no_token src (dis a) (le (a,true)) (le (a,false)) no
    have rest : ∀ j ∈ (Finset.univ.erase a).erase g, mass X j ≤ mass Y j := by
      intro j hj
      obtain ⟨jg,ja,_⟩ := (show j ≠ g ∧ j ≠ a ∧ j ∈ Finset.univ by simpa only
        [Finset.mem_erase] using hj)
      rcases many j ja with ⟨u,_⟩|v
      · exact False.elim (jg (holder u token))
      exact v.1
    have := Finset.sum_le_sum rest
    have ga : g ∈ Finset.univ.erase a := by simp [h]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add _ _ ga,← Finset.sum_erase_add _ _ ga] at cap
    omega
  have lower (g : I) : mass X g ≤ mass Y g := by
    by_cases h : g = a
    · subst g; exact one.1
    exact (regular g h).1
  have eq (g : I) : mass X g = mass Y g := by
    by_contra ne
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ lower i)
      ⟨g,Finset.mem_univ _,(lower g).lt_of_ne ne⟩
    exact lt.not_ge cap
  obtain ⟨_,same⟩ := one.2 (eq a)
  have stable (g : I) :
      (D g).Same (X (g, true)) (X (g, false)) (Y (g, true)) (Y (g, false)) := by
    by_cases e : g = a
    · subst g; exact same
    exact (regular g e).2 (eq g)
  rintro ⟨g,i⟩
  cases i with
  | false => exact (stable g).2.le
  | true => exact (stable g).1.le

end FairMany.PairBlock
