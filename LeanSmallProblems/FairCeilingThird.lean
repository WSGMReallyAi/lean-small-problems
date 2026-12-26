module

public import LeanSmallProblems.FairCeilingPrice
public import LeanSmallProblems.FairSwapWitness

/-! When every benchmark strictly exceeds singletons, the same binding
profile can be used at every switch. The third observer has a quantitative
upper bound on the personal charge, also away from equality. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j : I} {k t : ℕ} {p : I → ℕ}

variable [Finite G]

/-- The specified floor profile is kept unchanged. -/
theorem Base.recover (b : Base u (fun _ ↦ k + 1) F)
    (hu : ∀ i, StrictMono (u i))
    (q : ∀ i, Quiet u F i) : Recoverable u k (fun _ ↦ 1) F := by
  intro X x _ m j n
  have big := fail_large hu n
  have a : k + 1 < (X j).ncard := by
    by_contra! v
    obtain ⟨z,t⟩ := (ncard_pos (by toFinite_tac)).mp (show 0 < (X j).ncard by omega)
    exact leave_one hu v t (fun i ↦ (q i z).trans (m i)) n
  obtain ⟨A,s,w⟩ := exists_subset_card_eq (show k + 1 ≤ (X j).ncard by omega)
  obtain ⟨W,g,h⟩ := reflow_trim (u := u) (b := 1) x.1 s (by omega)
  refine ⟨W,g,?_⟩
  rw [h]
  exact b.cap j _ w ⟨X,x.1,s,fun i _ ↦ m i⟩

variable [Fintype I]

theorem Rate.total (r : Rate u F p) (x : Feasible X) (m : Meets u F X) (j : I) :
    Nat.card I + (X j).ncard + ∑ i, p i ≤ Nat.card G + p j + 1 := by
  have z := r.cost m j
  have d := excess (s := (X j).ncard - p j - 1) (j := j) x (r.cost m) (by omega)
  omega

lemma Rate.third (r : Rate u F p) (x : Feasible X) (m : Meets u F X)
    (g : outside_claim u (fun _ ↦ k) F i j X) :
    ∃ l ∈ others i j, Nat.card I + k + (∑ i, p i) + p l ≤ Nat.card G + p i := by
  obtain ⟨A,_,h,_,_,l,d,v,_⟩ := g
  change A.ncard + k = (X i).ncard at h
  have z : p l < A.ncard := lt_of_not_ge fun c ↦ (r _ _ c).not_ge ((m l).trans v.le)
  have := r.total x m i
  exact ⟨l,d,by omega⟩

variable [Nonempty I]

theorem Binding.third (b : Binding u k F) (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (q : ∀ i, Quiet u F i) (r : Rate u F p)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) (e : i ≠ j) :
    ∃ l ∈ others i j, Nat.card I + k + (∑ i, p i) + p l ≤ Nat.card G + max (p i) (p j) := by
  have live (l) (A : Set G) (z : u l (F l) ≤ u l A) : A.Nonempty := by
    by_contra! a
    exact (b.pos l).not_ge (a ▸ z : u l (F l) ≤ u l ∅)
  obtain ⟨X,Y,v,_⟩ := Front.switch hu b.att (b.toBase.recover hu q)
    (fun _ ↦ Nat.zero_lt_one) n e
  rcases v.third hu live (fun _ ↦ h) (by omega) with g | g
  · obtain ⟨l,t,c⟩ := r.third v.first.part.1 v.first.base g
    exact ⟨l,t,by omega⟩
  obtain ⟨l,t,c⟩ := r.third v.last.part.1 v.last.base g
  exact ⟨l,by rwa [other_comm],by omega⟩

theorem Binding.second (b : Binding u k F) (hu : ∀ i, StrictMono (u i))
    (q : ∀ i, Quiet u F i) (r : Rate u F p) (n : ¬ Solution u k) (i : I) :
    ∃ l, l ≠ i ∧ Nat.card I + k + (∑ i, p i) + p l ≤ Nat.card G + p i := by
  obtain ⟨X,x⟩ := Front.panel hu b.att {i}
  have t := x.unique hu (b.toBase.recover hu q) (fun _ ↦ Nat.zero_lt_one) n
  have bad : Fails u X k (X i) := show i ∈ failures u (fun _ ↦ k) X by rw [t]; exact rfl
  have c := r.total x.part.1 x.base i
  by_contra! v
  have a := fail_forces (s := (X i).ncard - k) hu x.base bad (by
    intro l e A w
    exact (r l A (by have := v l e; omega)).le)
  omega

/-- Equality is sufficient too if the smallest rate is attained by at
most two people. A strict separation at the next rate allows extra stock. -/
theorem two_low (hu : ∀ i, StrictMono (u i)) (h : 0 < k) (v : ∀ i, 0 < p i)
    (price : ∀ i, ∀ B, B.ncard ≤ p i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (e : i ≠ j)
    (z : ∀ l ∈ others i j, Nat.card G + max (p i) (p j) <
      Nat.card I + k + (∑ i, p i) + p l) : Solution u k := by
  by_contra n
  obtain ⟨_,b⟩ := obstruction hu h n
  have r := b.rate price
  obtain ⟨l,d,w⟩ := b.third hu h (fun l ↦ r.quiet (v l)) r m n e
  exact (z l d).not_ge w

theorem one_low (hu : ∀ i, StrictMono (u i)) (h : 0 < k) (v : ∀ i, 0 < p i)
    (price : ∀ i, ∀ B, B.ncard ≤ p i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (i : I) (z : ∀ l, l ≠ i → Nat.card G + p i < Nat.card I + k + (∑ i, p i) + p l) :
    Solution u k := by
  by_contra n
  obtain ⟨_,b⟩ := obstruction hu h n
  have r := b.rate price
  obtain ⟨l,d,w⟩ := b.second hu (fun l ↦ r.quiet (v l)) r n i
  exact (z l d).not_ge w

end FairMany.Ceiling
