module

public import LeanSmallProblems.FairFeeSolve
public import LeanSmallProblems.FairFeeZero

/-! Individual rates, including zero, with no separation between group and full coverage. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

lemma Rate.zero (t : Rate w 0 A) (h : A.Nonempty) :
    A.ncard = 1 ∧ Disjoint A (marked w) := by
  have e := t.eq
  unfold cost at e
  have := (ncard_pos (by toFinite_tac)).mpr h
  exact ⟨by omega,unmarked (by unfold cost; omega)⟩

variable [Fintype I] [Nonempty I]

theorem Rule.solve (r : Rule u F p w k) (hu : ∀ j, StrictMono (u j))
    (m : Nat.card G ≤ Nat.card I + 2 * k) : Solution u k := by
  by_cases h : ∀ j, 0 < p j
  · exact r.solve_pos h hu m
  push Not at h
  obtain ⟨q,l⟩ := h
  by_contra n
  let D := (Cheapest p)ᶜ
  have zero (j) (a : j ∉ D) : p j = 0 := by
    have := (notMem_compl_iff.mp a) q
    omega
  obtain ⟨Z,b⟩ := r.complete hu n m
  have fit (j) (a : j ∉ D) : (Z j).ncard = 1 ∧ Disjoint (Z j) (marked w) := by
    have g := b.fit j (notMem_empty _)
    rw [zero _ a] at g
    exact g.zero (r.ne b.pay j)
  have guard : Shelter u F D (marked w) Z :=
    ⟨b.good,b.pay,fun j o ↦ (fit _ o).1,fun j o ↦ (fit _ o).2⟩
  obtain ⟨W,a,top⟩ := guard.best
  obtain ⟨X,i,x,g,_⟩ := r.next hu n a.good a.pay
  have d : i ∉ D := notMem_compl_iff.mpr x.low
  have e : (X i).ncard = k + 1 := by rw [x.size,zero _ d]
  have t (j) (o : j ∈ D) (z) (s : z ∈ X j) (h : z ∉ marked w) : 2 ≤ (X j).ncard := by
    have v := x.normal j (fun y ↦ d (y ▸ o))
    have := (ncard_pos (by toFinite_tac)).mpr (r.ne x.pay j)
    by_contra! y
    have p' : 0 < p j := lt_of_not_ge fun g ↦ o fun _ ↦ g.trans (Nat.zero_le _)
    obtain ⟨z',m,u'⟩ := v.small p' (by omega)
    rw [u'] at s
    exact h ((mem_singleton_iff.mp s).symm ▸ m)
  have s (j) (a : j ∉ D) (n : j ≠ i) : (X j).ncard = 1 ∧ Disjoint (X j) (marked w) := by
    have g := x.normal j n
    rw [zero _ a] at g
    exact g.zero (r.ne x.pay j)
  have up (j) (o : j ∉ D) : u j (W j) ≤ u j (X j) := by
    simpa [same (notMem_compl_iff.mp o)] using g j
  obtain ⟨z,v,f⟩ := a.survivor top hu r.pos r.base.pos (fun j _ ↦ r.base.cap j)
    x.part x.pay up d (by omega) x.cold t s
  obtain ⟨j,h⟩ := Space.strict x.fail e (singleton_subset_iff.mpr v) (ncard_singleton z)
  exact h.want.not_ge (f j (notMem_compl_iff.mpr (x.cheap h)))

end FairMany.Fee
