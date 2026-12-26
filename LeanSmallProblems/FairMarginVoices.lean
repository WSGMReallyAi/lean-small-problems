module

public import LeanSmallProblems.FairMarginBlock

/-! Only people who can hold a large package somewhere need be left
at the floor. Every actual claimant then has a small blocking set
inside this same allocation's offending package. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i j : I} {S T : Set I} {h k r : ℕ} {A : Set G}

def voices (u : I → Set G → R) (X : I → Set G) (k : ℕ) (i : I) :=
  {j | ∃ A, Claim u X k j i A}

structure Complaint (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) (S : Set I)
    (X : I → Set G) (i : I) : Prop extends Best u F r h S X where
  bigSize : (X i).ncard = k + r + 1
  fail : Fails u X k (X i)
  cover : ∀ A ⊆ X i, A.ncard = r + 1 → ∃ j, Claim u X k j i A

structure Row (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) (S : Set I)
    (X : I → Set G) (i : I) : Prop extends Complaint u F k r h S X i where
  all : Sᶜ ⊆ possible u F k r h

variable [Finite I] [Finite G]

omit [Finite I] in
lemma bad_claim (hu : ∀ i, StrictMono (u i)) (g : Fails u X k (X i)) :
    ∃ j A, Claim u X k j i A := by
  have v := fail_large hu g
  obtain ⟨D,d,t⟩ := exists_subset_card_eq v.le
  have n : ¬ Safe u X (X i \ D) := fun s ↦ g ⟨D,d,t.le,s⟩
  unfold Safe at n
  push Not at n
  obtain ⟨j,p⟩ := n
  exact ⟨j,_,sdiff_subset,by rw [← t]; exact ncard_sdiff_add_ncard_of_subset d,p⟩

lemma Complaint.low_claims (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (y : Complaint u F k r h S X i)
    (jv : j ∈ voices u X k i) : (X j).ncard = r ∧ j ∉ S := by
  obtain ⟨_,d⟩ := jv
  exact y.claimant z hu a v d

lemma Complaint.hits (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (y : Complaint u F k r h S X i)
    (all : voices u X k i ⊆ possible u F k r h) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ P : I → Set G, (∀ j ∈ voices u X k i,
      Blocker u F r j (X i) (P j) ∧ (P j).ncard + r + Nat.card I + k ≤ Nat.card G) ∧
      k + 1 ≤ (Items P (voices u X k i)).ncard := by
  classical
  have get (j) (e : j ∈ voices u X k i) := by
    have d := y.low_claims a z hu v e
    exact tight_block a z hu y.toCamp y.bigSize m (all e) d.1
  choose! P b c using get
  refine ⟨P,fun l h ↦ ⟨b l h,c l h⟩,?_⟩
  by_contra! q
  have bound := ncard_inter_add_ncard_sdiff_eq_ncard (X i) (Items P (voices u X k i))
  have := ncard_le_ncard (show X i ∩ Items P (voices u X k i) ⊆ Items P (voices u X k i)
    from inter_subset_right)
  have := y.bigSize
  obtain ⟨A,s,t⟩ := exists_subset_card_eq
    (show r + 1 ≤ (X i \ Items P (voices u X k i)).ncard by omega)
  obtain ⟨l,g⟩ := y.cover A (s.trans sdiff_subset) t
  have e : l ∈ voices u X k i := ⟨A,g⟩
  obtain ⟨x,p,d⟩ := (b l e).hit A ⟨g.sub,t,(y.pay l).trans_lt g.want⟩
  exact (s p).2 ⟨l,e,d⟩

variable [Nonempty I]

theorem complaint (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (n : ¬ Solution u k)
    (s : supports u F S) (c : S.ncard = h) : ∃ X i, Complaint u F k r h S X i := by
  obtain ⟨X,x⟩ := best hu z r s c
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun t ↦
    n ⟨X,x.part z hu,x.po,t⟩)
  have g : Fails u X k (X i) := f
  obtain ⟨_,_,d⟩ := bad_claim hu g
  have v := (x.claim z hu a d).2.1
  refine ⟨X,i,x,v,g,fun A b w ↦ ?_⟩
  have e := threat (fun l ↦ le_refl (u l (X l))) g
    (show (X i).ncard = k + (r + 1) by omega) b w.ge
  unfold Safe at e
  push Not at e
  obtain ⟨l,q⟩ := e
  exact ⟨l,b,by omega,q⟩

theorem row (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (n : ¬ Solution u k) :
    ∃ S X i, Row u F k r h S X i := by
  let J := possible u F k r h
  obtain ⟨S,⟨s,v⟩,t⟩ := Set.Finite.exists_minimalFor (fun T ↦ T ∩ J)
    {T | supports u F T ∧ T.ncard = h} (by toFinite_tac) z.sharp
  obtain ⟨X,i,x⟩ := complaint a z hu n s v
  refine ⟨S,X,i,x,?_⟩
  intro j e
  by_contra g
  obtain ⟨Y,y,_⟩ := x.change z hu a x.bigSize e
  have d : insert j (S \ {i}) ∩ J ⊆ S ∩ J := by
    rintro l ⟨(rfl|q),h⟩
    · exact False.elim (g h)
    exact ⟨q.1,h⟩
  have p : i ∈ J := ⟨S,X,x.toCamp,x.bigSize⟩
  have r := (t (j := insert j (S \ {i})) ⟨y.possible,y.size⟩ d
    (a := i) ⟨x.big hu a x.bigSize,p⟩).1
  exact ((mem_insert_iff.mp r).resolve_left (fun w ↦ g (w ▸ p))).2 rfl

end FairMany.Margin
