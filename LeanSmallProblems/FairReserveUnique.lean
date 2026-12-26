module

public import LeanSmallProblems.FairReserveStep

/-! If all the surplus sits on targets T, the entire old reserve
can be moved into their union at the old utilities. Apply this to
two putative failed owners at the twice-budget boundary. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

variable [Finite G]

lemma Stage.safe (w : Stage u r W) (y : Feasible Y) (v : Meets u W Y)
    (z : r ≤ (Free Y).ncard) (a : A ⊆ Free Y) (d : A.ncard ≤ (Y q).ncard) :
    u q A ≤ u q (W q) := by
  by_contra! g
  obtain ⟨V,f,m,b,_,_,t⟩ := Space.put y (a.trans subset_union_right)
    (fun j _ ↦ v j) g.le
  have := w.strict f m (i := q) (by rwa [b])
  omega

variable [Finite I] [Nonempty I]

theorem shift_all (hu : ∀ j, StrictMono (u j)) (w : Stage u r W) (x : Feasible X)
    (v : Meets u W X) (h : Nat.card G + T.ncard ≤ (Items X T).ncard + Nat.card I) :
    ∃ Y, Stage u r Y ∧ Domain.same u W Y ∧ Free Y ⊆ Items X T ∧
      (∀ j, Y j = W j ∨ Y j = X j) := by
  obtain ⟨D,Y,c,y,l⟩ := common w x v T
  have t := ncard_inter_add_ncard_sdiff_eq_ncard (Items X T) (Free Y)
  have g := ncard_le_ncard (show Items X T ∩ Free Y ⊆ Free Y from inter_subset_right)
  have f := w.cap hu _ y.feasible y.meet
  have e : (Free Y).ncard = r := by omega
  have p := w.best _ y.feasible y.meet e.ge
  refine ⟨Y,⟨y.feasible,e,fun j ↦ (w.live j).trans_le (y.meet _),?_⟩,
    fun j ↦ le_antisymm (p _) (y.meet _),?_,fun j ↦ (em (j ∈ D)).imp (y.back j) (y.stay j)⟩
  · exact fun V a b d j ↦ (w.best V a (fun i ↦ (y.meet _).trans (b i)) d j).trans (y.meet j)
  have a : Items X T ∩ Free Y = Free Y := eq_of_subset_of_ncard_le inter_subset_right (by omega)
  exact a ▸ inter_subset_left

theorem Stage.spare (hu : ∀ j, StrictMono (u j)) (w : Stage u r W) (x : Feasible X)
    (v : Meets u W X) (h : (Items X T).ncard + Nat.card I ≥ Nat.card G + T.ncard) :
    ∃ A ⊆ Items X T, A.ncard = r ∧ ∀ a ∈ A, ∀ j, u j {a} ≤ u j (X j) := by
  obtain ⟨Y,y,b,s,_⟩ := shift_all hu w x v h
  refine ⟨_,s,y.left,?_⟩
  intro a t j
  have g : Meets u W Y := fun i ↦ (b i).ge
  exact (w.safe y.feasible g y.left.ge (singleton_subset_iff.mpr t)
    (by rw [ncard_singleton]; exact Axis.size_pos w.live g j)).trans (v j)

omit [Finite I] [Nonempty I] in
lemma two_items (x : Feasible X) (e : i ≠ j) :
    (Items X {i,j}).ncard = (X i).ncard + (X j).ncard := by
  have y : Disjoint (X i) (X j) := disjoint_left.mpr fun _ a b ↦ e (x a b)
  rw [show ({i,j} : Set I) = {i} ∪ {j} by ext; simp [or_comm],items_union,single_items,single_items,
    ncard_union_eq y]

omit [Nonempty I] in
theorem cost (w : Stage u r W) (x : Feasible X) (v : Meets u W X) (S : Set I) :
    (Items X S).ncard + Nat.card I + (Free X).ncard ≤ Nat.card G + S.ncard := by
  have := Domain.stock_count x S
  have := ncard_add_ncard_compl S
  have := items_bound (O := Sᶜ) x (fun j _ ↦ Axis.positive w.live v j)
  omega

theorem unique (hu : ∀ q, StrictMono (u q)) (w : Stage u r W) (t : 0 < r)
    (x : Feasible X) (v : Meets u W X) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (p : Fails u X k (X i)) (q : Fails u X k (X j)) : i = j := by
  by_contra d
  have a := fail_large hu p
  have b := fail_large hu q
  have z := cost w x v {i,j}
  rw [two_items x d,ncard_pair d] at z
  obtain ⟨A,s,h,f⟩ := w.spare hu x v (T := {i,j}) (by
    rw [two_items x d,ncard_pair d]; omega)
  obtain ⟨l,e⟩ := (ncard_pos (s := A) (by toFinite_tac)).mp (by omega)
  obtain ⟨u',d',g⟩ := s e
  rcases d' with rfl|rfl
  · exact Ceiling.leave_one hu (by omega) g (f _ e) p
  exact Ceiling.leave_one hu (by omega) g (f _ e) q

end FairMany.Retain
