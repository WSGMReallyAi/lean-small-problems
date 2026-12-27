module

public import LeanSmallProblems.FairSpaceGift
public import LeanSmallProblems.FairCeilingReserve

/-! Choose a second projected optimum without changing the first utility vector. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}


/-- Freeze utilities, never bundle identities. -/
structure Fixed (u : I → Set G → R) (F : I → Set G) (S : Set I)
    (H Y : I → Set G) : Prop where
  tight : Tight u H
  low : Meets u F H
  off : ∀ i ∉ S, H i = F i
  second : Panel u H {i | ¬ Short u H i} Y
  first : Panel u F S Y
  face : ∀ i ∈ S, u i (H i) = u i (Y i)

lemma Fixed.enough (p : Fixed u F S H Y) (s : j ∉ S) (c : Enough u F j b) :
    Enough u H j b := by
  intro A e z
  rw [p.off j s]
  exact c A e (z.lower p.low)

variable [Finite I] [Finite G]

theorem freeze (hu : ∀ i, StrictMono (u i)) (v : ∀ i, u i ∅ < u i (F i))
    (s : S.Nonempty) (x : Panel u F S X) :
    ∃ H Y, Fixed u F S H Y ∧ ∀ i ∈ S, u i (X i) = u i (Y i) := by
  classical
  let H (i : I) := if i ∈ S then X i else F i
  have : Nonempty I := s.to_subtype.map Subtype.val
  have a : attainable u H := by
    refine ⟨X,x.part.1,fun i ↦ ?_⟩
    unfold H
    split
    · exact le_rfl
    exact x.base i
  have low : Meets u F H := by
    intro i
    unfold H
    split
    · exact x.base i
    exact le_rfl
  have line (Z) (g : Meets u H Z) (i) (w : i ∈ S) : u i (X i) ≤ u i (Z i) := by
    simpa [H,w] using g i
  have down (Z) (g : Meets u H Z) : Meets u F Z := fun i ↦ (low i).trans (g i)
  have tight : Tight u H := by
    refine ⟨a,fun i ↦ (v i).trans_le (low i),fun W w g ↦ ⟨w,?_⟩⟩
    intro z
    by_contra! e
    have d : z ∈ Free W := e
    rw [x.all_used hu s w (down W g) (line W g)] at d
    exact d
  obtain ⟨Y,y⟩ := Front.panel hu a {i | ¬ Short u H i}
  have eq (i) (w : i ∈ S) : u i (X i) = u i (Y i) :=
    (line Y y.base i w).antisymm
      (x.top Y y.part.1 (down Y y.base) (line Y y.base) i w)
  refine ⟨H,Y,⟨tight,low,fun i n ↦ by simp [H,n],y,
    ⟨y.part,y.po,down Y y.base,?_⟩,fun i w ↦ by simpa [H,w] using eq i w⟩,eq⟩
  intro W w g z i e
  exact (x.top W w g (fun j f ↦ (eq j f).le.trans (z j f)) i e).trans (eq i e).le

end FairMany.Ceiling
