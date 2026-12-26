module

public import LeanSmallProblems.FairColdCover

/-! Two genuine strict claims from possibly different Pareto points,
simultaneously usable beside the same singleton matching. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

variable [Finite I] [Finite G]

omit [Finite I] in
theorem next_pair (x : Large u F k i X) (w : A.ncard ≤ k) :
    ∃ q B, Scale.Claim u X k q i B ∧ B.ncard = 2 ∧ Disjoint A B := by
  have z := ncard_inter_add_ncard_sdiff_eq_ncard (X i) A
  have := ncard_le_ncard (inter_subset_right (s := X i) (t := A))
  have := x.size
  obtain ⟨B,g,t⟩ := exists_subset_card_eq (show 2 ≤ (X i \ A).ncard by omega)
  obtain ⟨q,e⟩ := Space.strict x.bad x.size (g.trans sdiff_subset) t
  exact ⟨q,B,e,t,disjoint_left.mpr fun _ a b ↦ (g b).2 a⟩

omit [Finite I] [Finite G] in
lemma claim_pay (x : Large u F k i X) (w : Scale.Claim u X k q i A) :
    u q (F q) < u q A := (x.base _).trans_lt w.want

theorem together (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (g : ∀ j, Short u F j) (hk : 2 ≤ k) (x : Large u F k i X)
    (w : A.ncard ≤ k) :
    ∃ q B, Scale.Claim u X k q i B ∧ B.ncard = 2 ∧ Disjoint A B ∧
      i ≠ q ∧ Avoid u F {i,q} ∧ B ⊆ cold u F := by
  obtain ⟨q,B,z,d,y⟩ := next_pair x w
  have a := blocked l b.pos x z.sub (claim_pay x z).le (by omega)
  exact ⟨q,B,z,d,y,fun r ↦ a (r ▸ inside u F X i),
    pair_avoid b.pos g (full_zone l b x (by omega)) a,z.sub.trans (cold_large l b g x)⟩

theorem chain (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (g : ∀ j, Short u F j) (hk : 2 ≤ k) (x : Large u F k i X)
    (y : ∀ j, ∃ Y, Large u F k j Y) :
    ∃ j Y q A B, Large u F k j Y ∧ Scale.Claim u X k j i A ∧ Scale.Claim u Y k q j B ∧
      A.ncard = 2 ∧ B.ncard = 2 ∧ Disjoint A B ∧ j ≠ q ∧ Avoid u F {j,q} ∧
      A ⊆ cold u F ∧ B ⊆ cold u F := by
  obtain ⟨j,A,t,w,_⟩ := next_pair x (A := ∅) (by simp)
  obtain ⟨Y,u⟩ := y j
  obtain ⟨q,B,z,d,r,n,v,a⟩ := together b l g hk u (A := A) (by omega)
  exact ⟨j,Y,q,A,B,u,t,z,w,d,r,n,v,t.sub.trans (cold_large l b g x),a⟩

theorem shortage (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (g : ∀ j, Short u F j) (hk : 2 ≤ k) (x : Large u F k i X)
    (y : ∀ j, ∃ Y, Large u F k j Y)
    (s : Nat.card I ≤ (hot u F).ncard + 3) :
    Nat.card G + (hot u F).ncard = Nat.card I + Nat.card I + k := by
  have ll := lower_hot b.pos x
  have r : (hot u F).ncard < Nat.card I := by
    have f := Space.scarce b.pos g (show (univ : Set I).Nonempty from ⟨i,mem_univ _⟩)
    simpa [privateSet,hot,neighborhood] using f
  by_cases n : Nat.card I ≤ (hot u F).ncard + 1
  · have := empty_cover l b.cap b.pos g i n
    omega
  obtain ⟨j,Y,q,A,B,y,a,z,w,d,t,e,c,v,o⟩ := chain b l g hk x y
  by_cases p : Nat.card I ≤ (hot u F).ncard + 2
  · have := combine_one l b.cap b.pos g (claim_pay x a).le v p
    omega
  have := two_cover l b.cap c e (claim_pay x a).le (claim_pay y z).le v o t s
  omega

variable [Nonempty I]

theorem few (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    Nat.card I + Nat.card I + k ≤ Nat.card G + (hot u F).ncard ∧
      ((hot u F).ncard + 4 ≤ Nat.card I ∨
        Nat.card G + (hot u F).ncard = Nat.card I + Nat.card I + k) := by
  obtain ⟨g,_,y⟩ := everyone hu (by omega) b l m n
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨X,x⟩ := y i
  exact ⟨lower_hot b.pos x,or_iff_not_imp_left.mpr fun a ↦ shortage b l g hk x y (by omega)⟩

theorem many_singles (hu : ∀ i, StrictMono (u i)) (hk : 2 ≤ k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (s : Nat.card I + k + 4 ≤ Nat.card G)
    (a : Nat.card I ≤ (hot u F).ncard + 3) : Solution u k := by
  by_contra n
  obtain ⟨_,v⟩ := few hu hk b l m n
  omega

end FairMany.Cold
