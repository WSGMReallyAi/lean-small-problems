module

public import LeanSmallProblems.FairMarginVoices

/-! Closing the group of actual claimants. Fix the outside high
statuses and minimize the set of people who may be the selected
large owner. Every member can be selected, and every selected row
has all claimants in that same group. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i j : I} {S T J D : Set I} {h k r : ℕ}

def small (u : I → Set G → R) (F : I → Set G) (r : ℕ) :=
  {i | ∃ A : Set G, A.ncard = r ∧ u i A = u i (F i)}

def active (u : I → Set G → R) (F : I → Set G) (h : ℕ) (J B S : Set I) :=
  supports u F S ∧ S.ncard = h ∧ S \ J = B

structure Inside (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) (J S : Set I)
    (X : I → Set G) (i : I) : Prop extends Complaint u F k r h S X i where
  here : i ∈ J
  watch : voices u X k i ⊆ J

structure Team (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) (J B : Set I) : Prop where
  start : ∃ S, active u F h J B S
  rows : ∀ S, active u F h J B S → ∃ X i, Inside u F k r h J S X i

structure Minimal (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) (J B : Set I) :
    Prop extends Team u F k r h J B where
  short : ∀ D ⊂ J, ∀ C, ¬ Team u F k r h D C

variable {B : Set I}

lemma active.freeze (s : active u F h J B S) :
    active u F h (J \ {j}) (S \ (J \ {j})) S ∧
      ∀ T, active u F h (J \ {j}) (S \ (J \ {j})) T →
        active u F h J B T ∧ (j ∈ T ↔ j ∈ S) := by
  refine ⟨⟨s.1,s.2.1,rfl⟩,fun T t ↦ ⟨⟨t.1,t.2.1,?_⟩,?_⟩⟩
  · rw [← s.2.2]
    ext p
    have b := Set.ext_iff.mp t.2.2 p
    simp at b ⊢; grind
  simpa using Set.ext_iff.mp t.2.2 j

lemma active.change (s : active u F h J B S) (l : j ∈ J)
    (v : i ∈ J) (y : Camp u F h (insert j (S \ {i})) X) :
    active u F h J B (insert j (S \ {i})) := by
  refine ⟨y.possible,y.size,?_⟩
  rw [← s.2.2]; ext; simp; grind

variable [Finite I] [Finite G]

lemma Complaint.small (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F) (y : Complaint u F k r h S X i)
    (e : j ∈ voices u X k i) : j ∈ small u F r \ S := by
  have t := y.low_claims a z hu v e
  exact ⟨⟨_,t.1,y.low t.2⟩,t.2⟩

lemma Minimal.force (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (t : Minimal u F k r h J B) (l : j ∈ J) (s : active u F h J B S) :
    ∃ T, active u F h J B T ∧ (j ∈ T ↔ j ∈ S) ∧ ∀ X i,
      Inside u F k r h J T X i → (j ∈ T → i = j) ∧ (j ∉ T → j ∈ voices u X k i) := by
  obtain ⟨c,p⟩ := s.freeze (j := j)
  by_contra! n
  apply t.short (J \ {j}) ⟨sdiff_subset,fun a ↦ (a l).2 rfl⟩ _ ⟨⟨_,c⟩,?_⟩
  intro T b
  obtain ⟨d,w⟩ := p T b
  obtain ⟨X,i,x,g⟩ := n T d w
  have e : i ≠ j := by
    rintro rfl
    have q := x.big hu a x.bigSize
    grind
  have f : j ∉ voices u X k i := by
    intro q
    have b := (x.small a z hu v q).2
    grind
  exact ⟨X,i,x.toComplaint,⟨x.here,e⟩,fun u r ↦
    ⟨x.watch r,fun e ↦ f ((mem_singleton_iff.mp e) ▸ r)⟩⟩

lemma Minimal.owner (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (t : Minimal u F k r h J B) (l : j ∈ J) :
    ∃ S X, active u F h J B S ∧ Inside u F k r h J S X j := by
  have e : ∃ S, active u F h J B S ∧ j ∈ S := by
    obtain ⟨S,s⟩ := t.start
    by_cases b : j ∈ S
    · exact ⟨_,s,b⟩
    obtain ⟨X,i,x⟩ := t.rows _ s
    obtain ⟨_,y,_⟩ := x.change z hu a x.bigSize b
    exact ⟨_,s.change l x.here y,mem_insert _ _⟩
  obtain ⟨S,s,p⟩ := e
  obtain ⟨T,b,r,w⟩ := t.force a z hu v l s
  obtain ⟨X,i,x⟩ := t.rows _ b
  exact ⟨T,X,b,(w X i x).1 (r.mpr p) ▸ x⟩

lemma Minimal.claimant (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (v : Next u k r F)
    (t : Minimal u F k r h J B) (l : j ∈ J) :
    ∃ S X i, active u F h J B S ∧ Inside u F k r h J S X i ∧ j ∈ voices u X k i := by
  obtain ⟨S,X,s,x⟩ := t.owner a z hu v l
  obtain ⟨i,A,q⟩ := bad_claim hu x.fail
  have b : i ∈ voices u X k j := ⟨_,q⟩
  obtain ⟨_,y,_⟩ := x.change z hu a x.bigSize (x.small a z hu v b).2
  have n : i ≠ j := q.ne hu
  obtain ⟨T,d,p,w⟩ := t.force a z hu v l (s.change (x.watch b) l y)
  obtain ⟨Y,r,b⟩ := t.rows _ d
  exact ⟨T,Y,r,d,b,(w _ _ b).2 (by rw [p]; simp [n.symm])⟩

variable [Nonempty I]

theorem team (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (n : ¬ Solution u k) :
    ∃ J B, Minimal u F k r h J B := by
  obtain ⟨S,s,c⟩ := z.sharp
  have t : Team u F k r h univ ∅ := by
    refine ⟨⟨S,s,c,by simp⟩,fun T v ↦ ?_⟩
    obtain ⟨X,i,y⟩ := complaint a z hu n v.1 v.2.1
    exact ⟨X,i,y,mem_univ _,subset_univ _⟩
  obtain ⟨J,⟨B,b⟩,d⟩ := Set.Finite.exists_minimalFor id
    {J | ∃ B, Team u F k r h J B} (by toFinite_tac) ⟨univ,_,t⟩
  exact ⟨J,B,b,fun D p C w ↦ p.2 (d (j := D) ⟨C,w⟩ p.1)⟩

end FairMany.Margin
