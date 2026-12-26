module

public import LeanSmallProblems.FairCeilingOne

/-! Aggregate personal lower bounds at a single allocation. The failing
owner also pays the lowest personal charge in addition to the budget.
No exceptional coordinate has to be omitted from the sum. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i j : I} {k s : ℕ} {p : I → ℕ}

def Rate (u : I → Set G → R) (F : I → Set G) (p : I → ℕ) :=
  ∀ i, ∀ A : Set G, A.ncard ≤ p i → u i A < u i (F i)

lemma Rate.quiet (b : Rate u F p) (e : 0 < p i) : Quiet u F i :=
  fun z ↦ (b i {z} (by rwa [ncard_singleton])).le

lemma Rate.cost (b : Rate u F p) (m : Meets u F X) (i : I) : p i < (X i).ncard :=
  lt_of_not_ge fun v ↦ (b _ _ v).not_ge (m i)

lemma Binding.rate (b : Binding u k F)
    (r : ∀ i, ∀ B, B.ncard ≤ p i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A) :
    Rate u F p := by
  intro i B c
  obtain ⟨A,z,_,e⟩ := b.active i
  exact (r i B c _ z).trans_le e.le

variable [Finite G]

lemma fail_forces (hu : ∀ i, StrictMono (u i)) (m : Meets u F X) (n : Fails u X k (X j))
    (d : ∀ i, i ≠ j → ∀ B : Set G, B.ncard ≤ s → u i B ≤ u i (F i)) :
    k + s < (X j).ncard := by
  have v := fail_large hu n
  by_contra! a
  obtain ⟨A,r,t⟩ := exists_subset_card_eq v.le
  apply n
  refine ⟨A,r,t.le,?_⟩
  intro i
  by_cases e : i = j
  · subst i
    exact (hu j).monotone sdiff_subset
  have := ncard_sdiff_add_ncard_of_subset r
  exact (d i e _ (by omega)).trans (m i)

variable [Finite I]

/-- Take away the choice of paying the extra k goods by an expensive
person. There will be a failure at a minimum-rate coordinate. -/
theorem Binding.light [Nonempty I] (b : Binding u k F) (hu : ∀ i, StrictMono (u i))
    (r : Rate u F p) (n : ¬ Solution u k) :
    ∃ X j, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ Fails u X k (X j) ∧
      (∀ i, p j ≤ p i) ∧ k + p j < (X j).ncard := by
  obtain ⟨q,_,g⟩ := Set.Finite.exists_minimalFor p univ (by toFinite_tac) univ_nonempty
  have low (i) : p q ≤ p i := le_of_not_gt fun v ↦ v.not_ge (g (j := i) (mem_univ _) v.le)
  let D := {i | p q < p i}
  have a : Group u F k D := ⟨b.att,b.pos,fun i _ ↦ b.cap i,fun i d _ _ _ ↦
    r.quiet ((Nat.zero_le _).trans_lt d)⟩
  obtain ⟨X,x⟩ := Front.panel hu a.att Dᶜ
  obtain ⟨j,v,y⟩ := a.outside hu x ⟨q,show ¬ p q < p q from lt_irrefl _⟩ n
  have l (i) := (le_of_not_gt (show ¬ p q < p j from v)).trans (low i)
  exact ⟨X,j,x.part,x.po,x.base,y,l,fail_forces hu x.base y fun i _ B c ↦
    (r i B (c.trans (l i))).le⟩

omit [Finite I] in
theorem excess [Fintype I] (x : Feasible X) (q : ∀ i, p i < (X i).ncard)
    (a : s + p j < (X j).ncard) : Nat.card I + s + ∑ i, p i ≤ Nat.card G := by
  classical
  let w i := 1 + (if i = j then s else 0) + p i
  have v (i) : w i ≤ (X i).ncard := by
    by_cases e : i = j
    · subst i; simp only [w,ite_true]; omega
    have := q i
    simp only [w,ite_eq_right e]; omega
  have z := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge) x v
    Finset.univ univ (fun _ _ ↦ subset_univ _)
  simpa [w,Finset.sum_add_distrib,Nat.card_eq_fintype_card] using z

omit [Finite I] in
theorem Binding.bound [Fintype I] [Nonempty I] (b : Binding u k F)
    (hu : ∀ i, StrictMono (u i)) (r : Rate u F p) (n : ¬ Solution u k) :
    Nat.card I + k + ∑ i, p i ≤ Nat.card G := by
  obtain ⟨X,j,x,_,m,_,_,a⟩ := b.light hu r n
  exact excess x.1 (r.cost m) a

omit [Finite I] in
/-- The total price is measured above a single good per person. -/
theorem aggregate [Fintype I] [Nonempty I] (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (r : ∀ i, ∀ B, B.ncard ≤ p i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (c : Nat.card G < Nat.card I + k + ∑ i, p i) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  by_contra n
  obtain ⟨_,b⟩ := obstruction hu h n
  exact c.not_ge (b.bound hu (b.rate r) n)

end FairMany.Ceiling
