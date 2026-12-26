module

public import LeanSmallProblems.FairLocalTest

/-! A limit of the ordinal test, even on a positive additive profile. -/
@[expose] public section
namespace FairMany.Local.Example
open Set

abbrev Item (k : ℕ) := Bool × Fin (k + 1)

def own (k : ℕ) (i : Bool) : Set (Item k) := {x | x.1 = i}

noncomputable def value (k : ℕ) (i : Bool) (A : Set (Item k)) : ℕ :=
  A.ncard + (k + 1) * (A ∩ own k i).ncard

lemma count (k : ℕ) (i : Bool) : (own k i).ncard = k + 1 := by
  have e : own k i = range (fun j : Fin (k + 1) ↦ (i,j)) := by
    ext ⟨x,y⟩
    simp [own,eq_comm]
  rw [e,ncard_range_of_injective (by intro x y h; exact (Prod.mk.inj h).2),Nat.card_fin]

theorem good (k : ℕ) :
    Nat.card (Item k) = Nat.card Bool + 2 * k ∧
    (∀ i, StrictMono (value k i)) ∧ Partitioned (own k) ∧
    Efficient (value k) (own k) ∧ UniformEF 0 (value k) (own k) := by
  have total : Nat.card (Item k) = 2 * (k + 1) := by
    simp [Item]
  have upper (i : Bool) (A : Set (Item k)) (size : A.ncard ≤ k + 1) :
      value k i A ≤ value k i (own k i) := by
    unfold value
    rw [inter_self,count]
    exact Nat.add_le_add size (Nat.mul_le_mul_left _
      ((ncard_le_ncard inter_subset_right).trans (count k i).le))
  refine ⟨by simp [Nat.mul_add,add_comm],?_,⟨fun _ _ _ a b ↦ Eq.trans (Eq.symm a) b,
    fun x ↦ ⟨x.1,rfl⟩⟩,?_,?_⟩
  · intro i A B h
    exact Nat.add_lt_add_of_lt_of_le (ncard_lt_ncard h)
      (Nat.mul_le_mul_left _ (ncard_le_ncard (inter_subset_inter h.1 Subset.rfl)))
  · intro Y y base i
    have floor (j) : k + 1 ≤ (Y j).ncard := by
      have g := base j
      unfold value at g
      rw [inter_self,count] at g
      have := Nat.mul_le_mul_left (k + 1) ((ncard_le_ncard
        (inter_subset_right (s := Y j) (t := own k j))).trans (count k j).le)
      omega
    have dis : Disjoint (Y i) (Y (!i)) :=
      disjoint_left.mpr fun _ a b ↦ (by cases i <;> simp : i ≠ !i) (y a b)
    have lim := ncard_le_card (Y i ∪ Y (!i))
    rw [ncard_union_eq dis,total] at lim
    have := floor (!i)
    exact upper i _ (by omega)
  intro j
  exact ⟨∅,empty_subset _,by simp,fun i ↦ upper i _
    ((ncard_le_ncard sdiff_subset).trans (count k j).le)⟩

/-- No ranking passes the sufficient test, including the pivot filter.
The opposite block supplies a complete layer of reversed singletons. -/
theorem no_rank {L : Type*} [LinearOrder L] (k : ℕ) (hk : 0 < k) (w : Set (Item k) → L) :
    ∃ i X, 0 < X.ncard ∧ X.ncard ≤ k ∧
      (∃ B : Set (Item k), k < B.ncard ∧ ∀ A, A ⊂ B → value k i A < value k i X) ∧
      ¬ test k k (reversed (value k i) w k X) := by
  obtain ⟨x,_,lo⟩ := Set.Finite.exists_minimalFor (fun x : Item k ↦ w {x})
    univ (toFinite _) univ_nonempty
  let B := own k (!x.1)
  have n : B.ncard = k + 1 := count _ _
  have high (A : Set (Item k)) (a : A ⊆ B) : value k x.1 A < value k x.1 {x} := by
    have e : A ∩ own k x.1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y p
      have r : y.1 = !x.1 := a p.1
      exact (by cases x.1 <;> simp : x.1 ≠ !x.1) (Eq.trans (Eq.symm p.2) r)
    have t : {x} ∩ own k x.1 = {x} := inter_eq_self_of_subset_left
      (singleton_subset_iff.mpr rfl)
    unfold value
    rw [e,t,ncard_empty,ncard_singleton,Nat.mul_zero,Nat.mul_one]
    have := ncard_le_ncard a
    omega
  refine ⟨x.1,{x},by simp,by rw [ncard_singleton]; exact hk,⟨B,by omega,fun A a ↦ high A a.1⟩,
    fail_short (by decide : 0 < 1) hk n ?_⟩
  intro A a c
  obtain ⟨y,rfl⟩ := ncard_eq_one.mp c
  exact ⟨by rw [ncard_singleton]; exact hk,high _ a,
    le_of_not_gt fun g ↦ g.not_ge (lo (mem_univ y) g.le)⟩

/-- The reallocation filter removes *every* candidate obstruction on
the same instance, even if the common ranking is constant. -/
theorem unlocked (k : ℕ) (i : Bool) {X B : Set (Item k)}
    (x : X.ncard ≤ k) (big : k < B.ncard) : ¬ locked (value k) i X B := by
  rintro ⟨Y,p,_,rfl,stop⟩
  obtain ⟨A,a,c⟩ := exists_subset_card_eq (by rw [count]; omega : k ≤ (own k i).ncard)
  obtain ⟨W,⟨f,s,t⟩,e⟩ := Growing.reflow_trim (u := value k) (b := 1)
    (good k).2.2.1.1 a (by rw [count,c])
  have other (j : Bool) (ne : j ≠ i) : value k j (Y j) ≤ value k j (W j) := by
    have dis : Disjoint (Y i) (Y j) := disjoint_left.mpr fun _ u v ↦ ne (p.1 v u)
    have lim := ncard_le_card (Y i ∪ Y j)
    rw [ncard_union_eq dis,(good k).1] at lim
    have n : Nat.card Bool = 2 := by simp
    apply le_trans _ (t j ne)
    unfold value
    rw [inter_self,count]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _
      ((ncard_le_ncard inter_subset_right).trans (count k j).le))
  have bad := stop W ⟨f,s,other⟩
  rw [e] at bad
  apply bad.not_ge
  unfold value
  rw [inter_eq_self_of_subset_left a,c]
  exact Nat.add_le_add x (Nat.mul_le_mul_left _ ((ncard_le_ncard inter_subset_left).trans x))

end FairMany.Local.Example
