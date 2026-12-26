module

public import LeanSmallProblems.FairDomainDefect

/-! The people to be paid, the people counted for gains, the reserved
items, the two counts and additional personal constraints are independent
parameters. The two counts always refer to the same assignment. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

def any (I G : Type*) (_ : I) (_ : Set G) := True

def pay (u : I → Set G → R) (F : I → Set G) (S : Set I) (i : I) (A : Set G) :=
  (i ∈ S → u i (F i) ≤ u i A) ∧ (i ∉ S → A = ∅)

def gains (u : I → Set G → R) (F : I → Set G) (D : Set I) (X : I → Set G) :=
  {i | i ∈ D ∧ u i (F i) < u i (X i)}

def ask (u : I → Set G → R) (F : I → Set G) (C : I → Set G → Prop)
    (S T : Set I) (i : I) (A : Set G) :=
  pay u F S i A ∧ C i A ∧ (i ∈ T → i ∈ S ∧ u i (F i) < u i A)

def ticket (u : I → Set G → R) (F : I → Set G) (C : I → Set G → Prop)
    (S D T : Set I) (i : I) (A : Set G) :=
  pay u F S i A ∧ C i A ∧ (i ∈ T ↔ i ∈ S ∩ D ∧ u i (F i) < u i A)

/-- The exact two-dimensional image with S active and gains counted on D. -/
def Joint (u : I → Set G → R) (F : I → Set G) (C : I → Set G → Prop)
    (S D : Set I) (Z : Set G) (h s : ℕ) :=
  ∃ X, Witness (pay u F S) Z X ∧ (∀ i, C i (X i)) ∧
    (gains u F (S ∩ D) X).ncard = h ∧ (Free X).ncard = s

def Floor (u : I → Set G → R) (F : I → Set G) (C : I → Set G → Prop)
    (S D : Set I) (Z : Set G) (h s : ℕ) :=
  ∃ X, Witness (pay u F S) Z X ∧ (∀ i, C i (X i)) ∧
    h ≤ (gains u F (S ∩ D) X).ncard ∧ s ≤ (Free X).ncard

/-- With a list instead of a count this is the upper contour of the
free-goods function L(S,T) for a specified T of strict beneficiaries. -/
def Can (u : I → Set G → R) (F : I → Set G) (S T : Set I) (Z : Set G) (s : ℕ) :=
  Fits (ask u F (any I G) S T) Z s

lemma ask_iff :
    Witness (ask u F C S T) Z X ↔ Witness (pay u F S) Z X ∧
      (∀ i, C i (X i)) ∧ T ⊆ gains u F S X :=
  ⟨fun ⟨x,y,c⟩ ↦ ⟨⟨x,y,fun l ↦ (c l).1⟩,fun l ↦ (c l).2.1,fun l ↦ (c l).2.2⟩,
    fun ⟨⟨x,y,g⟩,w,z⟩ ↦ ⟨x,y,fun l ↦ ⟨g l,w l,fun e ↦ z e⟩⟩⟩

lemma ticket_iff :
    Witness (ticket u F C S D T) Z X ↔ Witness (pay u F S) Z X ∧
      (∀ i, C i (X i)) ∧ T = gains u F (S ∩ D) X := by
  constructor
  · rintro ⟨x,y,c⟩
    exact ⟨⟨x,y,fun l ↦ (c l).1⟩,fun l ↦ (c l).2.1,Set.ext fun l ↦ (c l).2.2⟩
  rintro ⟨⟨x,y,g⟩,w,rfl⟩
  exact ⟨x,y,fun l ↦ ⟨g l,w l,Iff.rfl⟩⟩

lemma can_iff :
    Can u F S T Z s ↔ ∃ X, Witness (pay u F S) Z X ∧ T ⊆ gains u F S X ∧
      s ≤ (Free X).ncard := by
  unfold Can Fits
  simp only [ask_iff,any,implies_true,true_and,and_assoc]

lemma gains_sub : gains u F S X ⊆ S := fun _ v ↦ v.1

lemma Can.sub (p : Can u F S T Z s) : T ⊆ S := by
  obtain ⟨_,_,w,_⟩ := can_iff.mp p
  exact w.trans gains_sub

lemma Can.mono (p : Can u F S T Z s) (d : E ⊆ T) (z : A ⊆ Z) (b : r ≤ s) :
    Can u F S E A r :=
  (Fits.mono p (K := ask u F (any I G) S E)
    (fun _ _ x ↦ ⟨x.1,x.2.1,fun e ↦ x.2.2 (d e)⟩) z).weaken b

lemma Can.fits [Finite G] (p : Can u F S T Z s) : s ≤ Nat.card G := by
  obtain ⟨X,_,_,b⟩ := can_iff.mp p
  exact b.trans (ncard_le_card _)

lemma Joint.floor (p : Joint u F C S D Z h s) (a : t ≤ h) (b : r ≤ s) :
    Floor u F C S D Z t r := by
  obtain ⟨X,x,g,m,w⟩ := p
  exact ⟨X,x,g,a.trans m.ge,b.trans w.ge⟩

theorem as_sets :
    Joint u F C S D Z h s ↔ ∃ T : Set I, T.ncard = h ∧ Exact (ticket u F C S D T) Z s := by
  constructor
  · rintro ⟨X,x,g,m,w⟩
    exact ⟨_,m,X,ticket_iff.mpr ⟨x,g,rfl⟩,w⟩
  rintro ⟨T,m,X,y,w⟩
  obtain ⟨x,g,rfl⟩ := ticket_iff.mp y
  exact ⟨X,x,g,m,w⟩

variable [Finite I]

theorem floor_sets :
    Floor u F C S D Z h s ↔ ∃ T ⊆ D, T.ncard = h ∧ Fits (ask u F C S T) Z s := by
  constructor
  · rintro ⟨X,x,c,e,y⟩
    obtain ⟨T,m,g⟩ := exists_subset_card_eq e
    exact ⟨T,fun _ p ↦ (m p).1.2,g,X,ask_iff.mpr ⟨x,c,
      fun i p ↦ ⟨(m p).1.1,(m p).2⟩⟩,y⟩
  rintro ⟨T,m,g,X,y,r⟩
  obtain ⟨x,t,v⟩ := ask_iff.mp y
  exact ⟨X,x,t,g.ge.trans (ncard_le_ncard (fun i a ↦ ⟨⟨(v a).1,m a⟩,(v a).2⟩)),r⟩

section
omit [Finite I]
variable [Fintype I] [Finite G]

theorem joint_iff :
    Joint u F C S D Z h s ↔ ∃ T : Set I, T.ncard = h ∧ ∃ d P,
      Menu (ticket u F C S D T) Z P d ∧ (∑ i, d i) + s = Nat.card G ∧ Access.Hall P d := by
  simp only [as_sets,exact_iff]

theorem floor_iff :
    Floor u F C S D Z h s ↔ ∃ T ⊆ D, T.ncard = h ∧ ∃ d P,
      Menu (ask u F C S T) Z P d ∧ (∑ i, d i) + s ≤ Nat.card G ∧ Access.Hall P d := by
  simp only [floor_sets,fits_iff]

end
end FairMany.Domain
