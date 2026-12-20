module

public import LeanSmallProblems.FairFlowTest
public import LeanSmallProblems.FairShareQuotas

/-! Projecting a shared-good market to local demands. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

def core (D : I → PairBlock G k) (p : I × Bool) := insert (D p.1).z (D p.1).M

lemma Family.core_unique (d : Family D) {x : G} {i j : I × Bool}
    (h : x ∈ core D i) (t : x ∈ core D j) (ne : i.1 ≠ j.1) : x = (D i.1).z := by
  rcases h with e|m
  · exact e
  rcases t with e|n
  · exact e.trans (d.common _ _)
  exact False.elim (disjoint_left.mp (d.apart ne) m n)

variable [Finite G]
lemma responds : CoreMonotone (market D) (core D) := by
  rintro ⟨g,i⟩ B C h n
  have s : B ∩ (D g).M ⊆ C := fun _ m ↦ h ⟨m.1,mem_insert_of_mem _ m.2⟩
  have l := (D g).level_mono i s (fun z ↦ h ⟨z,mem_insert _ _⟩)
  have t := ncard_le_ncard (show B ∩ (D g).M ⊆ C ∩ (D g).M from
    fun _ m ↦ ⟨s m,m.2⟩)
  rcases l.eq_or_lt with e|e
  · apply Prod.Lex.toLex_le_toLex.mpr
    refine .inr ⟨e,Prod.Lex.toLex_le_toLex.mpr ?_⟩
    exact t.eq_or_lt.elim (fun q ↦ .inr ⟨q,n⟩) .inl
  exact ((D g).gain i e).le

section
variable [Fintype I]

theorem Family.two_tests (d : Family D) (a : I) (p : Partitioned X) :
    Efficient (market D) X ↔ Flow.Tests (market D) (core D) Prod.fst X 2 := by
  classical
  have sh : Flow.Shared (core D) Prod.fst {(D a).z} :=
    fun _ _ _ h t ne ↦ Finset.mem_singleton.mpr
      ((d.core_unique h t ne).trans (d.common _ a))
  simpa using Flow.efficient_iff sh p responds (fun i ↦ (D i.1).strict i.2)

omit [Fintype I] [Finite G] in
lemma pair_dis (f : Feasible X) (g : I) : Disjoint (X (g,true)) (X (g,false)) :=
  disjoint_left.mpr fun _ x y ↦ Bool.false_ne_true (congrArg Prod.snd (f y x))
end
variable [Finite I]

/-- A group short of even one private good cannot simultaneously
hold an ordinary foreign good. No fairness assumption is needed. -/
theorem no_transit_of_unique
    (unique : ∀ ⦃x i j⦄, x ∈ core D i → x ∈ core D j → i.1 ≠ j.1 → x = (D i.1).z)
    (p : Partitioned X)
    (po : Efficient (market D) X) (miss : ¬ (D a).M ⊆ X (a,true) ∪ X (a,false))
    (i : Bool) : X (a,i) ⊆ core D (a,i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨x,hx,no⟩ := Set.not_subset.mp miss
  intro y hy
  by_contra out
  have n : x ∉ X (a,i) := by cases i <;> exact fun h ↦ no (by simp [h])
  have m : y ∉ (D a).M := fun e ↦ out (mem_insert_of_mem _ e)
  have z : (D a).z ≠ y := fun e ↦ out (e ▸ mem_insert _ _)
  let B := Equiv.swap x y ⁻¹' X (a,i)
  let Y (j : I × Bool) := if j = (a,i) then B else X j
  have ya : Y (a,i) = B := by simp [Y]
  have inc : market D (a,i) (X (a,i)) < market D (a,i) (Y (a,i)) := by
    rw [ya]; exact swap_gain hx m n hy z
  have pay (j) : market D j (X j) ≤ market D j (Y j) := by
    by_cases e : j = (a,i)
    · exact e.symm ▸ inc.le
    simp [Y,e]
  have protect (j) {t} (u : t ∈ Y j ∩ core D j) :
      t ∈ X j ∨ (t = x ∧ j = (a,i)) := by
    by_cases e : j = (a,i)
    · subst j
      by_cases q : t = x
      · exact .inr ⟨q,rfl⟩
      have l : t ≠ y := fun f ↦ out (f ▸ u.2)
      left
      simpa [ya,B,Equiv.swap_apply_of_ne_of_ne q l] using u.1
    left; simpa [Y,e] using u.1
  have away {j} (u : x ∈ core D j) (v : x ∈ X j) : False := by
    have eq : j.1 = a := by
      by_contra ne
      have t := unique (i := (a,i)) (mem_insert_of_mem _ hx) u (Ne.symm ne)
      exact (D a).outside (t ▸ hx)
    obtain ⟨g,l⟩ := j
    change g = a at eq
    subst g
    cases l <;> exact no (by simp [v])
  have f : Feasible (fun j ↦ Y j ∩ core D j) := by
    intro j l t v w
    rcases protect j v with c|⟨rfl,rfl⟩
    · rcases protect l w with h|⟨rfl,rfl⟩
      · exact p.1 c h
      exact False.elim (away v.2 c)
    rcases protect l w with h|⟨_,e⟩
    · exact False.elim (away w.2 h)
    exact e.symm
  have eq : Flow.cost X = Flow.cost Y := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : j = (a,i)
    · subst j
      rw [ya]
      exact (ncard_preimage_of_injective_subset_range (Equiv.swap x y).injective
        (by simp [(Equiv.swap x y).surjective.range_eq])).symm
    simp [Y,e]
  exact inc.not_ge ((Flow.necessary p po responds (fun j ↦ (D j.1).strict j.2) f pay).2 eq _)

theorem Family.no_transit (d : Family D) (p : Partitioned X)
    (po : Efficient (market D) X) (miss : ¬ (D a).M ⊆ X (a,true) ∪ X (a,false))
    (i : Bool) : X (a,i) ⊆ core D (a,i) :=
  no_transit_of_unique (fun _ _ _ ↦ d.core_unique) p po miss i

end FairMany.PairBlock
