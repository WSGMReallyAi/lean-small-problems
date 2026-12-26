module

public import LeanSmallProblems.FairDomainReplace

/-! The gain in spare capacity on dropping a coalition is an exact
price test on maximum reserve sets, without any submodularity. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

lemma rest_ask :
    rest (ask u F (any I G) S T) D = ask u F (any I G) (S \ D) (T \ D) := by
  funext i A
  apply propext
  by_cases d : i ∈ D
  · simp [rest,ask,pay,d,any]
  simp [rest,ask,pay,d,any]

def Gives (u : I → Set G → R) (F : I → Set G) (S T D : Set I) (Z : Set G)
    (P : I → Set G) (s : ℕ) :=
  Fits (pinned (ask u F (any I G) S T) D P) Z s

lemma Gives.toCan (p : Gives u F S T D Z P s) : Can u F S T Z s :=
  (show Fits _ _ _ from p).mono (fun _ _ g ↦ g.1) Subset.rfl

lemma gives_iff : Gives u F S T D Z P s ↔
    ∃ X, Witness (pay u F S) Z X ∧ T ⊆ gains u F S X ∧
      (∀ i ∈ D, X i = P i) ∧ s ≤ (Free X).ncard := by
  constructor
  · rintro ⟨X,⟨x,b,m⟩,d⟩
    have t : Witness (ask u F (any I G) S T) Z X := ⟨x,b,fun i ↦ (m i).1⟩
    exact ⟨X,(ask_iff.mp t).1,(ask_iff.mp t).2.2,fun i ↦ (m i).2,d⟩
  rintro ⟨X,x,t,v,d⟩
  have m : Witness (ask u F (any I G) S T) Z X := ask_iff.mpr ⟨x,fun _ ↦ trivial,t⟩
  exact ⟨X,⟨x.1,x.2.1,fun i ↦ ⟨m.2.2 i,v i⟩⟩,d⟩

variable [Finite G]

theorem replace_iff :
    Gives u F S T D Z P s ↔
      Allowed (ask u F (any I G) S T) D P Z ∧
      Can u F (S \ D) (T \ D) (Z ∪ Items P D) (s + (Items P D).ncard) := by
  rw [Gives,pinned_iff,rest_ask,Can]

theorem L.lower (l : L u F S T Z s)
    (a : Allowed (ask u F (any I G) S T) D P Z)
    (w : Can u F (S \ D) (T \ D) (Z ∪ Items P D) r) :
    r ≤ s + (Items P D).ncard := by
  have g : Gives u F S T D Z P (r - (Items P D).ncard) := by
    apply replace_iff.mpr
    refine ⟨a,?_⟩
    obtain ⟨X,x,v,y⟩ := can_iff.mp w
    have c := ncard_le_ncard (show Items P D ⊆ Free X from
      subset_union_right.trans x.2.1)
    exact can_iff.mpr ⟨X,x,v,by omega⟩
  have := l.top _ g.toCan
  omega

lemma Gives.remove (p : Gives u F S T D Z P s) :
    Can u F (S \ D) (T \ D) Z (s + (Items P D).ncard) :=
  (replace_iff.mp p).2.mono Subset.rfl subset_union_left le_rfl

theorem L.charge (l : L u F (S \ D) (T \ D) Z r)
    (p : Gives u F S T D Z P s) :
    s + (Items P D).ncard ≤ r := l.top _ p.remove

theorem L.equal (a : L u F S T Z s) (l : L u F (S \ D) (T \ D) Z r)
    (y : Allowed (ask u F (any I G) S T) D P Z) :
    (Gives u F S T D Z P s ∧ r ≤ s + (Items P D).ncard) ↔
      (Can u F (S \ D) (T \ D) (Z ∪ Items P D) r ∧ s + (Items P D).ncard ≤ r) := by
  constructor
  · rintro ⟨p,t⟩
    exact ⟨(replace_iff.mp p).2.mono Subset.rfl Subset.rfl t,l.charge p⟩
  rintro ⟨p,t⟩
  exact ⟨replace_iff.mpr ⟨y,p.mono Subset.rfl Subset.rfl t⟩,a.lower y p⟩

theorem L.barrier (a : L u F S T Z s)
    (w : Allowed (ask u F (any I G) S T) D P Z)
    (e : s + (Items P D).ncard < r)
    (x : Witness (pay u F (S \ D)) Z X) (p : T \ D ⊆ gains u F (S \ D) X)
    (z : (Free X).ncard = r) : (Items P D \ Free X).Nonempty := by
  by_contra! n
  have t : Items P D ⊆ Free X := sdiff_eq_empty.mp n
  have y : Can u F (S \ D) (T \ D) (Z ∪ Items P D) r :=
    can_iff.mpr ⟨X,⟨x.1,union_subset x.2.1 t,x.2.2⟩,p,z.ge⟩
  exact e.not_ge (a.lower w y)

end FairMany.Domain
