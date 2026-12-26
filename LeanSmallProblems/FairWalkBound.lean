module

public import LeanSmallProblems.FairWalkSingle
public import LeanSmallProblems.FairSurplus

/-! At level one there must be a *third* person outside the actual
claimants, in addition to the two distinct strict payments. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Front Ceiling Raise Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {p j i : I} {S J B : Set I}
  {h k : ℕ}

variable [Finite I] [Finite G]

lemma linked (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k 1 F) (t : Minimal u F k 1 h J B) :
    ∃ S X i p, Inside u F k 1 h J S X i ∧ Pair u F X p := by
  obtain ⟨S,s⟩ := t.start
  obtain ⟨X,i,x⟩ := t.rows _ s
  obtain ⟨j,A,c⟩ := bad_claim hu x.fail
  rcases pair_either a z hu v t x c with ⟨p,y,_⟩|⟨_,_,_,y,_,_,_,p,_⟩
  · exact ⟨S,X,i,_,x,y⟩
  exact ⟨_,_,_,_,y,p⟩

lemma rest (a : Window u k 1 F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (hk : 0 < k) (v : Next u k 1 F) (x : Complaint u F k 1 h S X i)
    (w : Pair u F X p) (d : Nat.card I + k + 2 < Nat.card G) :
    (voices u X k i).ncard + 3 ≤ Nat.card I := by
  classical
  have size := w.2
  have c := x.bigSize
  have ne : i ≠ p := by intro t; subst p; omega
  have off : voices u X k i ⊆ ({i,p} : Set I)ᶜ := by
    rintro l e (rfl|q)
    · exact (x.low_claims a z hu v e).2 (x.big hu a c)
    have t : l = p := q
    subst l; have := (x.low_claims a z hu v e).1; omega
  have b := ncard_add_ncard_compl ({i,p} : Set I)
  rw [ncard_pair ne] at b
  by_contra! n
  have eq := eq_of_subset_of_ncard_le off (by omega)
  have y (l : I) : (X l).ncard = 1 + (if l = i then k + 1 else 0) +
      (if l = p then 1 else 0) := by
    by_cases g : l = i
    · subst l; simp [ne,c]; omega
    by_cases f : l = p
    · subst l; simp [ne.symm,size]
    have r : l ∈ voices u X k i := by rw [eq]; simp [g,f]
    simp [g,f,(x.low_claims a z hu v r).1]
  let := Fintype.ofFinite I
  have m := (x.part z hu).sum_sizes
  simp only [y,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
    ← Nat.card_eq_fintype_card,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at m
  omega

variable [Nonempty I]

lemma greater (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    Nat.card I + k + 2 < Nat.card G := by
  by_contra! b
  exact n (rim_surplus (d := 2) hu hk (by omega) (by omega))

theorem first (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k)
    (t : Obstruction u k 1 h F J B) :
    2 ≤ h ∧ ∃ S X i p, Inside u F k 1 h J S X i ∧ Pair u F X p ∧
      (voices u X k i).ncard + 3 ≤ Nat.card I := by
  obtain ⟨S,X,i,p,x,q⟩ := linked t.window t.limit hu t.next t.team
  exact ⟨two t.window t.limit hu hk t.next t.team,S,X,i,p,x,q,
    rest t.window t.limit hu hk t.next x.toComplaint q (greater hu hk m n)⟩

theorem local_first (a : Window u k 1 F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (v : Next u k 1 F)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (test : Nat.card I ≤ 4 ∨
      (Nat.card I - 3) * (Nat.card G - (Nat.card I + k + 1)) ≤ k) :
    Solution u k := by
  by_contra n
  obtain ⟨_,_,t⟩ := local_obstruction a z hu v m n
  obtain ⟨_,_,X,i,_,x,_,b⟩ := first hu hk m n t
  obtain ⟨p,_,_,g⟩ := t.rows _ _ _ x
  have d := Nat.mul_le_mul_right (Nat.card G - (Nat.card I + k + 1))
    (show (voices u X k i).ncard ≤ Nat.card I - 3 from Nat.le_sub_of_add_le b)
  omega

theorem level_test (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Scale.Gap (u i) k) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (test : Nat.card I ≤ 4 ∨
      (Nat.card I - 3) * (Nat.card G - (Nat.card I + k + 1)) ≤ k)
    (later : ∀ r, 2 ≤ r → Nat.card I * r + k + 1 ≤ Nat.card G →
      ((Margin.ties u k r).ncard - 1) * (Nat.card G - (Nat.card I + k + r)) ≤ k) :
    Solution u k := by
  by_contra n
  obtain ⟨r,h,F,J,B,t⟩ := obstruction hu hk gap m n
  by_cases c : r = 1
  · subst r; exact n (local_first t.window t.limit hu hk t.next m test)
  have := t.size
  have := t.window.pos
  exact (Nat.not_succ_le_self k) (t.layer.2.trans (later r (by omega) (by omega)))

end FairMany.Walk
