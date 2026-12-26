module

public import LeanSmallProblems.FairSpaceMain
public import LeanSmallProblems.FairAccessHall

/-! Exact Hall certificates for arbitrary personal families of allowed
bundles. Pool choices may depend on size but must be common to all
coalition inequalities. No substitutability is assumed. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

def Witness (C : I → Set G → Prop) (Z : Set G) (X : I → Set G) :=
  Feasible X ∧ Z ⊆ Free X ∧ ∀ i, C i (X i)

def Exact (C : I → Set G → Prop) (Z : Set G) (s : ℕ) :=
  ∃ X, Witness C Z X ∧ (Free X).ncard = s

def Fits (C : I → Set G → Prop) (Z : Set G) (s : ℕ) :=
  ∃ X, Witness C Z X ∧ s ≤ (Free X).ncard

def Pool (C : I → Set G → Prop) (Z : Set G) (i : I) (d : ℕ) (P : Set G) :=
  P ⊆ Zᶜ ∧ d ≤ P.ncard ∧ ∀ A ⊆ P, A.ncard = d → C i A

def Mode (C : I → Set G → Prop) (Z : Set G) (i : I) (d : ℕ) (P : Set G) :=
  Pool C Z i d P ∧ ∀ Q, P ⊆ Q → Pool C Z i d Q → Q ⊆ P

def Menu (C : I → Set G → Prop) (Z : Set G) (P : I → Set G) (d : I → ℕ) :=
  ∀ i, Mode C Z i (d i) (P i)

lemma Witness.off (x : Witness C Z X) (i) : X i ⊆ Zᶜ :=
  fun _ a z ↦ x.2.1 z i a

lemma Fits.weaken (p : Fits C Z s) (e : t ≤ s) : Fits C Z t := by
  obtain ⟨X,x,f⟩ := p
  exact ⟨X,x,e.trans f⟩

lemma Fits.mono (p : Fits C Z s) (f : ∀ i A, C i A → K i A) (g : B ⊆ Z) :
    Fits K B s := by
  obtain ⟨X,⟨x,z,c⟩,t⟩ := p
  exact ⟨X,⟨x,g.trans z,fun i ↦ f i _ (c i)⟩,t⟩

variable [Finite G]

theorem mode_iff :
    (A ⊆ Zᶜ ∧ C i A) ↔ ∃ P, Mode C Z i A.ncard P ∧ A ⊆ P := by
  constructor
  · rintro ⟨s,g⟩
    have m : Pool C Z i A.ncard A :=
      ⟨s,le_rfl,fun B t d ↦ (eq_of_subset_of_ncard_le t d.ge).symm ▸ g⟩
    obtain ⟨P,⟨p,w⟩,v⟩ := Set.Finite.exists_maximalFor id
      {P | Pool C Z i A.ncard P ∧ A ⊆ P} (by toFinite_tac) ⟨A,m,Subset.rfl⟩
    exact ⟨P,⟨p,fun Q t q ↦ v (j := Q) ⟨q,w.trans t⟩ t⟩,w⟩
  rintro ⟨P,h,t⟩
  exact ⟨t.trans h.1.1,h.1.2.2 A t rfl⟩

section
variable [Fintype I]

lemma total (x : Feasible X) : (∑ i, (X i).ncard) + (Free X).ncard = Nat.card G := by
  rw [x.sum_sizes,show Free X = (⋃ i, X i)ᶜ by ext; simp [Free]]
  exact ncard_add_ncard_compl _

omit [Fintype I] in
theorem cards [Finite I] (C : I → Set G → Prop) (Z : Set G) (d : I → ℕ) :
    (∃ X, Witness C Z X ∧ ∀ i, (X i).ncard = d i) ↔
      ∃ P, Menu C Z P d ∧ Access.Hall P d := by
  constructor
  · rintro ⟨X,x,e⟩
    have get (i) : ∃ P, Mode C Z i (d i) P ∧ X i ⊆ P := by
      rw [← e]
      exact mode_iff.mp ⟨x.off i,x.2.2 i⟩
    choose P p t using get
    exact ⟨P,p,Access.supports x.1 t (fun i ↦ (e i).ge)⟩
  rintro ⟨P,m,y⟩
  obtain ⟨X,x,t,w⟩ := Access.hall_iff.mp y
  refine ⟨X,⟨x,?_,fun i ↦ (m i).1.2.2 _ (t i) (w i)⟩,w⟩
  exact fun _ a i v ↦ (m i).1.1 (t i v) a

theorem exact_iff :
    Exact C Z s ↔ ∃ d P, Menu C Z P d ∧ (∑ i, d i) + s = Nat.card G ∧ Access.Hall P d := by
  constructor
  · rintro ⟨X,x,e⟩
    obtain ⟨P,p,t⟩ := (cards C Z (fun i ↦ (X i).ncard)).mp ⟨X,x,fun _ ↦ rfl⟩
    exact ⟨_,P,p,by rw [← e]; exact total x.1,t⟩
  rintro ⟨d,P,p,e,t⟩
  obtain ⟨X,x,y⟩ := (cards C Z d).mpr ⟨P,p,t⟩
  have a := total x.1
  simp only [y] at a
  exact ⟨X,x,by omega⟩

theorem fits_iff :
    Fits C Z s ↔ ∃ d P, Menu C Z P d ∧ (∑ i, d i) + s ≤ Nat.card G ∧ Access.Hall P d := by
  constructor
  · rintro ⟨X,x,e⟩
    obtain ⟨d,P,p,r,a⟩ := exact_iff.mp (show Exact C Z (Free X).ncard from ⟨X,x,rfl⟩)
    exact ⟨d,P,p,by omega,a⟩
  rintro ⟨d,P,p,e,t⟩
  obtain ⟨X,x,y⟩ := (cards C Z d).mpr ⟨P,p,t⟩
  have a := total x.1
  simp only [y] at a
  exact ⟨X,x,by omega⟩

theorem cut_iff :
    ¬ Fits C Z s ↔ ∀ d P, Menu C Z P d → (∑ i, d i) + s ≤ Nat.card G →
      ∃ B : Finset I, (Access.area P B).ncard < ∑ i ∈ B, d i := by
  rw [fits_iff]
  unfold Access.Hall
  push Not
  rfl

end

end FairMany.Domain
