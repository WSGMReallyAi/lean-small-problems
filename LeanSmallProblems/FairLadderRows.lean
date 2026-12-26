module

public import LeanSmallProblems.FairLadderFixed

/-! Dual witnesses for the stopping test. In a counterexample every
coordinate is active somewhere, even for a rule which selects just
one owner at a time. The reserve can vary across those witnesses. -/
@[expose] public section
namespace FairMany.Ladder
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H L X Y : I → Set G} {E P : Policy I G} {b c : Stock I G}
  {i : I} {K : I → ℕ} {A : Set G}

def Obstacle (u : I → Set G → R) (K : I → ℕ) (E : Policy I G)
    (b : Stock I G) (H : I → Set G) :=
  ∀ i, ∃ Y, i ∈ E Y ∧ OwnerRow u (K i) H i (b Y i) Y

theorem Obstacle.stop (z : Obstacle u K E b H) : Stop u E b H := by
  intro i A s
  obtain ⟨Y,e,y⟩ := z i
  obtain ⟨W,w,a⟩ := s Y y.part y.po y.base e
  exact a.trans (y.limit W w)

/-- More eligibility requirements or a larger reserve make a certificate
stronger. It still works when only a subfamily is monitored. -/
lemma Lift.reduce (s : Lift u P c F i A) (sub : ∀ Y, E Y ⊆ P Y)
    (size : ∀ Y, ∀ i ∈ E Y, b Y i ≤ c Y i) : Lift u E b F i A := by
  intro Y y p m e
  obtain ⟨W,⟨w,h,g⟩,a⟩ := s Y y p m (sub Y e)
  exact ⟨W,⟨w,(size Y i e).trans h,g⟩,a⟩

lemma Stop.reduce (z : Stop u E b H) (sub : ∀ Y, E Y ⊆ P Y)
    (size : ∀ Y, ∀ i ∈ E Y, b Y i ≤ c Y i) : Stop u P c H :=
  fun i _ s ↦ z i _ (s.reduce sub size)

lemma clear.good (s : clear u E F) (v : Valid u K E) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧ BudgetEF K u Y := by
  obtain ⟨Y,y,p,m,e⟩ := s
  refine ⟨Y,y,p,m,?_⟩
  by_contra n
  exact (v.active Y (not_forall.mp n)).ne_empty e

lemma blocked (v : Valid u K E)
    (n : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (F : I → Set G) :
    ¬ clear u E F := by
  intro e
  obtain ⟨Y,y,p,_,g⟩ := e.good v
  exact n ⟨Y,y,p,g⟩

variable [Finite G]

lemma seed
    (cap : ∀ Y, ∀ i ∈ E Y, b Y i ≤ (Y i).ncard) :
    Ready u E b (fun _ ↦ ∅) := by
  refine ⟨⟨fun _ ↦ ∅,by simp [Feasible],fun _ ↦ le_rfl⟩,?_⟩
  intro i Y y _ _ e
  obtain ⟨W,w,z⟩ := reflow_trim (u := u) (b := b Y i) y.1 (empty_subset (Y i))
    (by simpa using cap Y i e)
  exact ⟨W,w,by rw [z]⟩

lemma seed_budget (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (cap : ∀ Y, ∀ i ∈ E Y, b Y i ≤ K i + 1) : Ready u E b (fun _ ↦ ∅) :=
  seed fun Y i d ↦ (cap Y i d).trans (fail_large hu (v.sound Y d))

variable [Finite I] [Nonempty I]

theorem Ready.rise (a : Ready u E b F) (hu : ∀ i, StrictMono (u i))
    (pos : positive E b) (n : ¬ clear u E F) (i : I) :
    ∃ A, u i (F i) < u i A := by
  obtain ⟨Y,_,_,_,j,d,W,w,m,s⟩ := a.spare hu n
  obtain ⟨X,_,_,h,_⟩ := boost w hu {i} (by rw [ncard_singleton]; exact (pos Y j d).trans_le s)
  exact ⟨_,(m i).trans_lt (h i rfl)⟩

theorem Stop.rows (z : Stop u E b H) (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (pos : positive E b) (a : Ready u E b H) (n : ¬ clear u E H) :
    Obstacle u K E b H := by
  intro i
  obtain ⟨A,d,r⟩ := Set.Finite.exists_minimalFor (u i)
    {A | u i (H i) < u i A} (by toFinite_tac) (a.rise hu pos n i)
  change u i (H i) < u i A at d
  have h : ¬ Lift u E b H i A := fun q ↦ d.not_ge (z i A q)
  unfold Lift at h
  push Not at h
  obtain ⟨Y,y,p,m,e,g⟩ := h
  refine ⟨Y,e,y,p,m,v.sound Y e,?_⟩
  intro W w
  apply le_of_not_gt
  intro l
  exact (g W w).not_ge (r l (g W w).le)

structure Endpoint (u : I → Set G → R) (K : I → ℕ) (E : Policy I G)
    (b : Stock I G) (F H : I → Set G) : Prop where
  path : ∃ t, Run u E b F H t
  ready : Ready u E b H
  rows : Obstacle u K E b H

theorem endpoint (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (pos : positive E b) (a : Ready u E b F) (n : ¬ clear u E F) :
    ∃ H, Endpoint u K E b F H := by
  obtain ⟨H,t,r,h,x⟩ := a.converge hu pos n
  have z : Stop u E b H := x.best
  have l : Ready u E b H := ⟨h,x.step⟩
  exact ⟨H,⟨t,r⟩,l,z.rows hu v pos l fun w ↦ n (w.down r.up)⟩

end FairMany.Ladder
