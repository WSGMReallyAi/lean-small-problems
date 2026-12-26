module

public import LeanSmallProblems.FairFrontierPanel

/-! A simultaneous increase of utility floors. A step can name any
nonempty subset of the failed owners at each point and choose the
reserve separately for each point and owner. If its destination is
not attainable, the last reachable face gives a solution. -/

@[expose] public section
namespace FairMany.Ladder
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H L X Y : I → Set G} {S : Set I} {E : Policy I G} {i : I}

abbrev Stock (I G : Type*) := (I → Set G) → I → ℕ

variable {b : Stock I G}

def positive (E : Policy I G) (b : Stock I G) :=
  ∀ Y, ∀ i ∈ E Y, 0 < b Y i

def clear (u : I → Set G → R) (E : Policy I G) (F : I → Set G) :=
  ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ E X = ∅

/-- A coordinate requirement. It makes no reference to the other new
coordinates, which can be supplied by independent arguments. -/
def Lift (u : I → Set G → R) (E : Policy I G) (b : Stock I G)
    (F : I → Set G) (i : I) (A : Set G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Meets u F Y → i ∈ E Y →
    ∃ W, Reflow u Y i (b Y i) W ∧ u i A ≤ u i (W i)

def Step (u : I → Set G → R) (E : Policy I G) (b : Stock I G)
    (F H : I → Set G) := ∀ i, Lift u E b F i (H i)

def Ready (u : I → Set G → R) (E : Policy I G) (b : Stock I G) (F : I → Set G) :=
  attainable u F ∧ Step u E b F F

lemma Step.restrict (s : Step u E b F H) (g : Meets u F L) : Step u E b L H :=
  fun i Y y p m d ↦ s i Y y p (fun l ↦ (g l).trans (m l)) d

lemma Step.weaken (s : Step u E b F H) (g : Meets u L H) : Step u E b F L := by
  intro i Y y p m d
  obtain ⟨W,w,a⟩ := s i Y y p m d
  exact ⟨W,w,(g i).trans a⟩

/-- At an intermediate profile L between F and H, any active owner
can be reset as far as the *new* target. -/
lemma Step.reset (s : Step u E b F H) (f : Meets u F L) (g : Meets u L H)
    (x : Partitioned X) (p : Efficient u X) (m : Meets u L X) (e : i ∈ E X) :
    ∃ W, Reflow u X i (b X i) W ∧ Meets u L W ∧ u i (H i) ≤ u i (W i) := by
  obtain ⟨W,w,c⟩ := s.restrict f i X x p m e
  refine ⟨W,w,?_,c⟩
  intro j
  by_cases a : j = i
  · rw [a]; exact (g i).trans c
  exact (m j).trans (w.2.2 j a)

variable [Finite I] [Finite G]

theorem Step.panel (s : Step u E b F H) (hu : ∀ i, StrictMono (u i))
    (pos : positive E b) (f : Meets u F L) (g : Meets u L H)
    (x : Panel u L {i} X) (a : u i (X i) ≤ u i (H i)) : E X = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨j,e⟩
  obtain ⟨W,w,r,t⟩ := s.reset f g x.part x.po x.base e
  have v : u i (X i) ≤ u i (W i) := by
    by_cases d : i = j
    · exact a.trans (by rwa [d])
    exact w.2.2 i d
  have d := x.all_used hu (singleton_nonempty i) w.1 r fun l h ↦
    by rwa [mem_singleton_iff.mp h]
  have := (pos X j e).trans_le w.2.1
  rw [d,ncard_empty] at this
  exact Nat.lt_irrefl 0 this

variable [Nonempty I]

/-- The same feasible assignment meets *all* new coordinates, or a
complete PO point with no active owner is already available. -/
theorem Step.advance (s : Step u E b F H) (hu : ∀ i, StrictMono (u i))
    (pos : positive E b) (a : attainable u F) (g : Meets u F H) :
    clear u E F ∨ Ready u E b H := by
  classical
  let A := {S : Set I | ∃ Y, Feasible Y ∧ Meets u F Y ∧ ∀ i ∈ S, u i (H i) ≤ u i (Y i)}
  obtain ⟨Y,w,m⟩ := a
  obtain ⟨S,⟨Z,z,l,h⟩,mx⟩ := Set.Finite.exists_maximalFor id A (by toFinite_tac)
    ⟨∅,Y,w,m,by simp⟩
  by_cases d : S = univ
  · subst S
    exact .inr ⟨⟨Z,z,fun i ↦ h i (mem_univ _)⟩,s.restrict g⟩
  obtain ⟨i,di⟩ := nonempty_compl.mpr d
  let L j := if j ∈ S then H j else F j
  have f : Meets u F L := by intro j; unfold L; split <;> first | exact g j | exact le_rfl
  have v : Meets u L H := by intro j; unfold L; split <;> first | exact le_rfl | exact g j
  have r : Meets u L Z := by
    intro j
    unfold L
    split <;> first | exact h j (by assumption) | exact l j
  obtain ⟨X,x⟩ := Front.panel hu ⟨Z,z,r⟩ {i}
  have t : Meets u F X := fun j ↦ (f j).trans (x.base j)
  refine .inl ⟨X,x.part,x.po,t,s.panel hu pos f v x ?_⟩
  apply le_of_not_gt
  intro q
  have k : insert i S ∈ A := by
    refine ⟨X,x.part.1,t,?_⟩
    rintro j (rfl | y)
    · exact q.le
    simpa [L,y] using x.base j
  exact di ((show insert i S ⊆ S from mx k (subset_insert _ _)) (mem_insert i S))

/-- A simultaneous step that lands in a nonempty cone either solves
the problem there or still leaves the stipulated goods free. -/
theorem Ready.spare (a : Ready u E b F) (hu : ∀ i, StrictMono (u i))
    (n : ¬ clear u E F) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧ ∃ i ∈ E Y,
      ∃ W, Feasible W ∧ Meets u F W ∧ b Y i ≤ (Free W).ncard := by
  obtain ⟨X,x,m⟩ := a.1
  obtain ⟨Y,y,c,p,h⟩ := extend hu x
  have v : Meets u F Y := fun j ↦ (m j).trans (h j)
  obtain ⟨i,e⟩ : (E Y).Nonempty := by_contradiction fun z ↦
    n ⟨Y,⟨y,c⟩,p,v,not_nonempty_iff_eq_empty.mp z⟩
  obtain ⟨W,w,r,_⟩ := a.2.reset (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ⟨y,c⟩ p v e
  exact ⟨Y,⟨y,c⟩,p,v,i,e,W,w.1,r,w.2.1⟩

end FairMany.Ladder
