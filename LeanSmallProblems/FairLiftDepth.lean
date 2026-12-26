module

public import LeanSmallProblems.FairLiftPivot

/-! Degrees of strict improvement count attainable utility levels, with
ties counted once. A reserve reduction can be spent separately in each
row and the resulting lower bounds hold simultaneously. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {i j : I}
  {F H W X Y : I → Set G} {E : Policy I G} {b c : Stock I G}
  {d K : I → ℕ} {v : Set G → R} {A B : Set G} {k a t : ℕ}

def lower (v : Set G → R) (A : Set G) := range v ∩ Set.Iic (v A)

noncomputable def level (v : Set G → R) (A : Set G) := (lower v A).ncard

variable [Finite G]

lemma lower_fin (v : Set G → R) (A) : (lower v A).Finite :=
  (finite_range v).subset inter_subset_left

lemma level_mono (g : v A ≤ v B) : level v A ≤ level v B :=
  ncard_le_ncard (show lower v A ⊆ lower v B from fun _ z ↦
    ⟨z.1,le_trans z.2 g⟩) (lower_fin v B)

lemma level_strict (g : v A < v B) : level v A < level v B := by
  refine ncard_lt_ncard ⟨fun _ z ↦ ⟨z.1,le_trans z.2 g.le⟩,?_⟩ (lower_fin v B)
  intro d
  exact g.not_ge (d (a := v B) ⟨⟨B,rfl⟩,le_rfl⟩).2

lemma level_le : level v A ≤ level v B ↔ v A ≤ v B :=
  ⟨fun d ↦ le_of_not_gt fun g ↦ (level_strict g).not_ge d,level_mono⟩

omit [Finite G] in
lemma level_empty (h : StrictMono v) : level v ∅ = 1 := by
  have eq : lower v ∅ = {v ∅} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨B,rfl⟩,z⟩
      exact mem_singleton_iff.mpr (le_antisymm z (h.monotone (empty_subset _)))
    exact singleton_subset_iff.mpr ⟨⟨_,rfl⟩,le_rfl⟩
  rw [level,eq,ncard_singleton]

variable [Finite I]

lemma steps (hu : ∀ i, StrictMono (u i)) (w : Feasible W) (i : I)
    (room : a + t ≤ (Free W).ncard) :
    ∃ X, Feasible X ∧ Meets u W X ∧ a ≤ (Free X).ncard ∧
      level (u i) (W i) + t ≤ level (u i) (X i) := by
  induction t generalizing W with
  | zero => exact ⟨W,w,fun _ ↦ le_rfl,room,by simp⟩
  | succ t ih =>
    obtain ⟨Y,y,m,g,s⟩ := boost_reserve (S := {i}) (b := a + t) hu w
      (by rw [ncard_singleton]; omega)
    obtain ⟨X,x,v,h,p⟩ := ih y s
    have := level_strict (g i rfl)
    exact ⟨X,x,fun j ↦ (m j).trans (v j),h,by omega⟩

/-- The exact free stock of any replacement at the same row gives a
lower bound. The instance does not have to be a uniform-budget one. -/
lemma depth (hu : ∀ i, StrictMono (u i)) (y : OwnerRow u k H i a Y)
    (w : Reflow u Y i a W) :
    level (u i) (W i) + (Free W).ncard ≤ level (u i) (H i) + a := by
  obtain ⟨X,x,m,s,g⟩ := steps hu w.1 i (a := a) (t := (Free W).ncard - a) (by
    have := w.2.1; omega)
  have v := level_mono (y.limit X ⟨x,s,fun j e ↦ (w.2.2 j e).trans (m j)⟩)
  omega

theorem bound (hu : ∀ i, StrictMono (u i)) (r : Step u E b F F)
    (y : OwnerRow u k H i (c Y i) Y) (e : i ∈ E Y) (m : Meets u F H)
    (z : c Y i + t ≤ b Y i) : level (u i) (F i) + t ≤ level (u i) (H i) := by
  obtain ⟨W,⟨w,s,h⟩,v⟩ := r i Y y.part y.po (fun l ↦ (m l).trans (y.base l)) e
  have a := depth hu y (W := W) ⟨w,by omega,h⟩
  have := level_mono v
  omega

variable [Nonempty I]

/-- All levels requested independently can be realized at a single
endpoint. Retain the new reserve, not merely the new utilities. -/
theorem joint (hu : ∀ i, StrictMono (u i)) (v : Valid u K E) (pos : positive E c)
    (a : Ready u E b F) (n : ¬ clear u E F)
    (z : ∀ Y, ∀ i ∈ E Y, c Y i + d i ≤ b Y i) :
    ∃ H, Endpoint u K E c F H ∧ ∀ i, level (u i) (F i) + d i ≤ level (u i) (H i) := by
  have q : Ready u E c F :=
    ⟨a.1,fun i ↦ Lift.reduce (a.2 i) (fun _ ↦ Subset.rfl) (fun X j e ↦
      le_trans (Nat.le_add_right _ _) (z X j e))⟩
  obtain ⟨H,h⟩ := endpoint hu v pos q n
  obtain ⟨_,p⟩ := h.path
  refine ⟨H,h,fun i ↦ ?_⟩
  obtain ⟨Y,e,y⟩ := h.rows i
  exact bound (c := c) hu a.2 y e p.up (z Y i e)

theorem levels (hu : ∀ i, StrictMono (u i)) (v : Valid u K E) (pos : positive E c)
    (a : Ready u E b F) (n : ¬ clear u E F)
    (z : ∀ Y, ∀ i ∈ E Y, c Y i + d i ≤ b Y i) :
    ∃ W, Feasible W ∧ (∀ i, level (u i) (F i) + d i ≤ level (u i) (W i)) ∧
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧
        ∃ i ∈ E Y, c Y i ≤ (Free W).ncard := by
  obtain ⟨H,h,g⟩ := joint hu v pos a n z
  obtain ⟨_,p⟩ := h.path
  obtain ⟨Y,y,t,m,i,e,W,w,f,s⟩ := h.ready.spare hu fun a ↦ n (a.down p.up)
  exact ⟨W,w,fun j ↦ (g j).trans (level_mono (f j)),Y,y,t,
    fun j ↦ (p.up j).trans (m j),i,e,s⟩

end FairMany.Raise
