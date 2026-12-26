module

public import LeanSmallProblems.FairBetween

/-! Simultaneous changes of the floors. A policy may protect some
owners even at points where their own deletion test fails. All
unprotected owners can release goods together. -/
@[expose] public section
namespace FairMany.Front
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {K : I → ℕ}
  {F H X Y W : I → Set G} {b : ℕ} {i : I}

abbrev Policy (I G : Type*) := (I → Set G) → Set I

def failures (u : I → Set G → R) (K : I → ℕ) (Y : I → Set G) : Set I :=
  {i | Fails u Y (K i) (Y i)}

variable {E : Policy I G}

structure Valid (u : I → Set G → R) (K : I → ℕ) (E : Policy I G) : Prop where
  sound : ∀ Y, E Y ⊆ failures u K Y
  active : ∀ Y, (failures u K Y).Nonempty → (E Y).Nonempty

lemma all_valid (u : I → Set G → R) (K : I → ℕ) :
    Valid u K (failures u K) := ⟨fun _ ↦ Subset.rfl,fun _ ↦ id⟩

/-- A simultaneous reallocation. The agents outside E Y retain their
actual values at Y. Even agents in E Y must meet the specified floors. -/
structure Move (u : I → Set G → R) (E : Policy I G) (b : ℕ)
    (F Y W : I → Set G) : Prop where
  feasible : Feasible W
  spare : b ≤ (Free W).ncard
  paid : Meets u F W
  keep : ∀ i, i ∉ E Y → u i (Y i) ≤ u i (W i)

def OpenAt (u : I → Set G → R) (E : Policy I G) (b : ℕ) (F : I → Set G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Meets u F Y → (E Y).Nonempty →
    ∃ W, Move u E b F Y W

def attainable (u : I → Set G → R) (F : I → Set G) :=
  ∃ X, Feasible X ∧ Meets u F X

structure Peak (u : I → Set G → R) (E : Policy I G) (b : ℕ) (F : I → Set G) : Prop where
  feasible : attainable u F
  movable : OpenAt u E b F
  maximal : ∀ H, Meets u F H → attainable u H → OpenAt u E b H → Meets u H F

/-- Only changed coordinates among the permitted owners can block a move.
The same Y works for every reallocation and every choice of unused stock. -/
structure Cut (u : I → Set G → R) (E : Policy I G) (b : ℕ) (F H Y : I → Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  higher : Meets u H Y
  active : (E Y).Nonempty
  witness : ∃ W, Move u E b F Y W
  loss : ∀ W, Move u E b F Y W → ∃ i ∈ E Y, u i (W i) < u i (H i)

lemma Cut.changed (c : Cut u E b F H Y) :
    ∃ i ∈ E Y, u i (F i) < u i (H i) := by
  obtain ⟨W,w⟩ := c.witness
  obtain ⟨i,a,g⟩ := c.loss W w
  exact ⟨i,a,(w.paid i).trans_lt g⟩

theorem Peak.cut (p : Peak u E b F) (h : Meets u F H)
    (a : attainable u H) (g : ∃ i, u i (F i) < u i (H i)) :
    ∃ Y, Cut u E b F H Y := by
  have stop : ¬ OpenAt u E b H := by
    obtain ⟨i,t⟩ := g
    exact fun v ↦ t.not_ge (p.maximal H h a v i)
  unfold OpenAt at stop
  push Not at stop
  obtain ⟨Y,y,po,hi,e,n⟩ := stop
  refine ⟨Y,y,po,hi,e,p.movable Y y po (fun j ↦ (h j).trans (hi j)) e,?_⟩
  intro W w
  by_contra! z
  apply n W
  refine ⟨w.feasible,w.spare,?_,w.keep⟩
  intro i
  by_cases t : i ∈ E Y
  · exact z i t
  exact (hi i).trans (w.keep i t)

lemma Move.from_one (h : Reflow u Y i b W) (g : Meets u F Y)
    (v : u i (F i) ≤ u i (W i)) (e : i ∈ E Y) : Move u E b F Y W := by
  refine ⟨h.1,h.2.1,?_,fun l n ↦ h.2.2 l fun z ↦ n (z.symm ▸ e)⟩
  intro l
  by_cases z : l = i
  · rwa [z]
  exact (g l).trans (h.2.2 l z)

lemma of_individual (v : Valid u K E) (h : RecoverAt u K (fun _ ↦ b) F) :
    OpenAt u E b F := by
  rintro Y y po g ⟨i,e⟩
  obtain ⟨W,w,a⟩ := h Y y po g i (v.sound Y e)
  exact ⟨W,Move.from_one w g a e⟩

variable [Finite I] [Finite G]

omit [Finite I] in
lemma bottom (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (limit : ∀ i, b ≤ K i + 1) : OpenAt u E b (fun _ ↦ ∅) := by
  rintro Y y _ g ⟨i,e⟩
  have bad : Fails u Y (K i) (Y i) := v.sound Y e
  obtain ⟨W,w,_⟩ := reflow_trim (u := u) (b := b) y.1 (empty_subset (Y i))
    (by rw [ncard_empty,zero_add]; exact (limit i).trans (fail_large hu bad))
  exact ⟨W,Move.from_one w g ((hu i).monotone (empty_subset _)) e⟩

theorem ascend (a : attainable u H) (o : OpenAt u E b H) :
    ∃ F, Meets u H F ∧ Peak u E b F := by
  let S := {F | Meets u H F ∧ attainable u F ∧ OpenAt u E b F}
  let vec (F : I → Set G) (i : I) := u i (F i)
  obtain ⟨F,⟨m,f,r⟩,best⟩ := Set.Finite.exists_maximalFor vec S (by toFinite_tac)
    ⟨H,fun _ ↦ le_rfl,a,o⟩
  refine ⟨F,m,f,r,fun X h x y ↦ ?_⟩
  exact best (j := X) ⟨fun i ↦ (m i).trans (h i),x,y⟩ h

theorem exists_peak (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (limit : ∀ i, b ≤ K i + 1) : ∃ F, Peak u E b F := by
  obtain ⟨F,_,p⟩ := ascend (o := bottom hu v limit)
    ⟨fun _ ↦ ∅,by simp [Feasible],fun _ ↦ le_rfl⟩
  exact ⟨F,p⟩

lemma Peak.free [Nonempty I] (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (p : Peak u E b F) (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ W, Feasible W ∧ Meets u F W ∧ b ≤ (Free W).ncard := by
  obtain ⟨X,x,a⟩ := p.feasible
  obtain ⟨Y,y,c,po,h⟩ := extend hu x
  have e : (failures u K Y).Nonempty :=
    not_forall.mp (show ¬ BudgetEF K u Y from fun z ↦ no ⟨Y,⟨y,c⟩,po,z⟩)
  obtain ⟨W,w⟩ := p.movable Y ⟨y,c⟩ po (fun i ↦ (a i).trans (h i)) (v.active Y e)
  exact ⟨W,w.feasible,w.paid,w.spare⟩

end FairMany.Front
