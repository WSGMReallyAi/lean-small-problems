module

public import LeanSmallProblems.FairLocalStock
public import LeanSmallProblems.FairEnvelopeHit

/-! Disjoint demands at the common floors, including the odd boundary. -/
@[expose] public section
namespace FairMany.Local
open Set Growing Envelope

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F : I → Set G} {M : I → I → Set G} {k d : ℕ}

def layer (u : I → Set G → R) (F : I → Set G) (d : ℕ) (P : Set G) :=
  {A | A ⊆ P ∧ FloorDemand u F d A}

variable (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
  (hk : 0 < k) (m : Nat.card G ≤ Nat.card I + k + d) (hd : 3 ≤ d)
include h hu hk m hd

/-- Any 2d+1 goods contain two disjoint demands of size d.
Their observers may coincide. -/
theorem two (i : I) (P : Set G) (size : 2 * d + 1 ≤ P.ncard) :
    ¬ overlap (layer u F d P) := by
  intro inter
  have avoid (A) (a : A ∈ layer u F d P) :
      ∃ Q, calm u F d Q ∧ Q.ncard = d + 1 ∧ Q ⊆ P \ A := by
    have := ncard_sdiff_add_ncard_of_subset a.1
    have := a.2.1
    obtain ⟨Q,q,n⟩ := exists_subset_card_eq (by omega : d + 1 ≤ (P \ A).ncard)
    refine ⟨Q,?_,n,q⟩
    intro B b c l
    exact le_of_not_gt fun g ↦ inter A a B ⟨b.trans (q.trans sdiff_subset),c,l,g⟩
      (disjoint_left.mpr fun _ x y ↦ (q (b y)).2 x)
  obtain ⟨A,a,b⟩ := dense h hu hk m hd i P (by omega)
  obtain ⟨Q,q,n,sub⟩ := avoid A ⟨a,b⟩
  obtain ⟨L,c,all⟩ := common_kernel h hu hk m hd q n i
  have lp := (all Q q n).trans (sub.trans sdiff_subset)
  obtain ⟨x,t⟩ := (ncard_pos (s := L) (by toFinite_tac)).mp (by omega)
  have := ncard_le_ncard_sdiff_add_ncard L {x}
  rw [ncard_singleton] at this
  obtain ⟨D,e,r⟩ := exists_subset_card_eq (by omega : 2 ≤ (L \ {x}).ncard)
  have := ncard_le_ncard_sdiff_add_ncard P {x}
  rw [ncard_singleton] at this
  obtain ⟨W,f,w,z⟩ := exists_subsuperset_card_eq
    (e.trans (sdiff_subset_sdiff_left lp)) (by omega : D.ncard ≤ d + 1)
    (by omega : d + 1 ≤ (P \ {x}).ncard)
  have fail : ¬ calm u F d W := fun p ↦ (w (all W p z t)).2 rfl
  unfold calm Safe at fail
  push Not at fail
  obtain ⟨B,v,s,l,g⟩ := fail
  obtain ⟨U,y,j,o⟩ := avoid B ⟨v.trans (w.trans sdiff_subset),s,l,g⟩
  have dis : Disjoint D B := disjoint_left.mpr fun _ a b ↦
    (o (all U y j (e a).1)).2 b
  have lim := ncard_le_ncard (union_subset f v)
  rw [ncard_union_eq dis] at lim
  omega

/-- At least r pairwise disjoint witnesses. The extra good works
simultaneously for all r ≥ 2. -/
theorem packing (i : I) (r : ℕ) (hr : 2 ≤ r) (P : Set G) (size : r * d + 1 ≤ P.ncard) :
    ∃ S ⊆ layer u F d P, S.ncard = r ∧ S.PairwiseDisjoint id := by
  classical
  induction r, hr using Nat.le_induction generalizing P with
  | base =>
    have bad := two h hu hk m hd i P size
    unfold Envelope.overlap at bad
    push Not at bad
    obtain ⟨A,a,B,b,dis⟩ := bad
    have ne : A ≠ B := by
      rintro rfl
      have := a.2.1
      rw [show A = ∅ from disjoint_self.mp dis,ncard_empty] at this
      omega
    refine ⟨{A,B},insert_subset a (singleton_subset_iff.mpr b),ncard_pair ne,?_⟩
    intro U p V q n
    simp only [mem_insert_iff,mem_singleton_iff] at p q
    change Disjoint U V
    rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> first
      | exact dis
      | exact dis.symm
      | exact False.elim (n rfl)
  | succ r hr ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨A,a,b⟩ := dense h hu hk m hd i P (by have := Nat.mul_le_mul_right d hr; omega)
    have := ncard_sdiff_add_ncard_of_subset a
    have := b.1
    obtain ⟨S,s,c,p⟩ := ih (P \ A) (by omega)
    have apart (B) (q : B ∈ S) : Disjoint A B :=
      disjoint_left.mpr fun _ x y ↦ ((s q).1 y).2 x
    have out : A ∉ S := by
      intro q
      have := b.1
      rw [show A = ∅ from disjoint_self.mp (apart A q),ncard_empty] at this
      omega
    refine ⟨insert A S,insert_subset ⟨a,b⟩ (fun _ q ↦
      ⟨(s q).1.trans sdiff_subset,(s q).2⟩),by rw [ncard_insert_of_notMem out,c],?_⟩
    intro U x V y n
    rcases x with rfl|x <;> rcases y with rfl|y
    · exact False.elim (n rfl)
    · exact apart _ y
    · exact (apart _ x).symm
    exact p x y n

end FairMany.Local
