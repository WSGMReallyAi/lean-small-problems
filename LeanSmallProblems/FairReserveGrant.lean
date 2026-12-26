module

public import LeanSmallProblems.FairReserveTeam

/-! A package strictly preferred at the actual allocation can be
delivered and the old package of each recipient recovered. The
net loss in reserve is at most m - n - k. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

structure Source (u : I → Set G → R) (W X Y : I → Set G) (r : ℕ) (i : I) : Prop where
  feasible : Feasible Y
  meet : Meets u W Y
  choice : ∀ j, Y j = W j ∨ Y j = X j
  cost : (X i \ Free Y).ncard + Nat.card I + r ≤ Nat.card G + 1

variable [Finite I] [Finite G]

theorem source (w : Stage u r W) (x : Feasible X) (v : Meets u W X) (i : I) :
    ∃ Y, Source u W X Y r i := by
  obtain ⟨D,Y,_,y,a⟩ := common w x v {i}
  rw [single_items,ncard_singleton] at a
  exact ⟨Y,y.feasible,y.meet,fun j ↦ (em (j ∈ D)).imp (y.back j) (y.stay j),a⟩

omit [Finite I] in
theorem Source.room (y : Source u W X Y r i)
    (m : Nat.card G ≤ Nat.card I + k + d) (z : (X i).ncard = k + s) :
    s + r ≤ (X i ∩ Free Y).ncard + d + 1 := by
  have := y.cost
  have := ncard_inter_add_ncard_sdiff_eq_ncard (X i) (Free Y)
  omega

omit [Finite I] in
theorem Source.grant (y : Source u W X Y r i) (v : Meets u W X)
    (t : Internal P T) (a : Items P T ⊆ Free Y) (b : ∀ j ∈ T, u j (X j) < u j (P j)) :
    ∃ V, Feasible V ∧ Meets u W V ∧ (∀ j ∈ T, V j = P j) ∧
      (∀ j ∉ T, V j = Y j) ∧
      (Free V).ncard + (Items P T).ncard = (Free Y).ncard + (Items Y T).ncard := by
  have f : Domain.Witness (Domain.pay u W univ) ∅ Y :=
    Domain.all_pay.mpr ⟨y.feasible,y.meet⟩
  have p : Domain.Allowed (Domain.pay u W univ) T P ∅ := by
    refine ⟨disjoint_empty _,?_,fun _ w _ g _ l n ↦ t w g l n⟩
    exact fun j d ↦ ⟨fun _ ↦ (v j).trans (b j d).le,fun e ↦ False.elim (e (mem_univ _))⟩
  obtain ⟨V,w,d,c,h⟩ := Domain.count_exchange f p (fun j _ ↦ f.2.2 j)
    (a.trans subset_union_left)
  exact ⟨V,w.1,(Domain.all_pay.mp w).2,d,c,h⟩

omit [Finite I] in
theorem Source.toll (y : Source u W X Y r i) (w : Stage u r W) (v : Meets u W X)
    (t : Internal P T) (a : Items P T ⊆ Free Y) (b : ∀ j ∈ T, u j (X j) < u j (P j))
    (z : T.Nonempty) :
    (Free Y).ncard + (Items Y T).ncard < r + (Items P T).ncard := by
  obtain ⟨V,f,g,h,_,c⟩ := y.grant v t a b
  obtain ⟨j,e⟩ := z
  have q := w.strict f g (i := j) (by rw [h j e]; exact (v j).trans_lt (b j e))
  omega

omit [Finite I] in
theorem Source.receive (y : Source u W X Y r i) (w : Stage u r W) (v : Meets u W X)
    (p : Scale.Claim u X k q i A) (a : A ⊆ Free Y)
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ V, Feasible V ∧ Meets u W V ∧ V q = A ∧ (∀ j, j ≠ q → V j = Y j) ∧
      (Free V).ncard < r ∧
      r + (Y q).ncard ≤ (Free V).ncard + d + 1 ∧ r ≤ (Free V).ncard + d := by
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨V,f,g,h,e,c⟩ := y.grant v t (by rwa [single_items])
    (by rintro j (rfl : j = q); exact p.want)
  rw [single_items,single_items] at c
  have b : V q = A := h _ rfl
  have r' := w.strict f g (i := q) (by rw [b]; exact (v _).trans_lt p.want)
  have := y.room m (s := A.ncard) (by have := p.count; omega)
  have := ncard_le_ncard (show X i ∩ Free Y ⊆ Free Y from inter_subset_right)
  have := Axis.size_pos w.live y.meet q
  exact ⟨V,f,g,b,e,r',by omega,by omega⟩

end FairMany.Retain
