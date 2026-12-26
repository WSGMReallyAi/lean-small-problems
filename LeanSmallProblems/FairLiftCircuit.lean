module

public import LeanSmallProblems.FairLiftPivot

/-! Minimal impossible simultaneous demands. All active owners belong
to the intersection of every circuit that is one coordinate short.
The same exchange supports arbitrary choices in a tied group. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {D S T Q : Set I} {j i : I}

structure Circuit (u : I → Set G → R) (F : I → Set G) (D : Set I) : Prop where
  bad : ¬ supports u F D
  proper : ∀ S ⊂ D, supports u F S

def critical (u : I → Set G → R) (F : I → Set G) (T : Set I) :=
  {C | Circuit u F C ∧ ∃ i, C \ {i} ⊆ T}

lemma Circuit.remove (c : Circuit u F D) (e : i ∈ D) : supports u F (D \ {i}) :=
  c.proper _ ⟨sdiff_subset,fun h ↦ (h e).2 rfl⟩

lemma Circuit.block (c : Circuit u F D) (d : D \ {i} ⊆ T) : i ∈ Block u F T := by
  intro h
  apply c.bad (smaller h _)
  intro j e
  by_cases n : j = i
  · exact mem_insert_iff.mpr (.inl n)
  exact .inr (d ⟨e,n⟩)

lemma Pivot.inter (p : Pivot u F T j) (d : D ∈ critical u F T) : j ∈ D := by
  obtain ⟨c,i,a⟩ := d
  by_contra n
  apply c.block (i := i) (T := T \ {j}) _ (p.2 i)
  intro l e
  exact ⟨a e,fun z ↦ n ((mem_singleton_iff.mp z) ▸ e.1)⟩

variable [Finite I]

lemma circuit (n : ¬ supports u F T) : ∃ S ⊆ T, Circuit u F S := by
  obtain ⟨S,⟨a,v⟩,z⟩ := Set.Finite.exists_minimalFor id {S | S ⊆ T ∧ ¬ supports u F S}
    (by toFinite_tac) ⟨T,Subset.rfl,n⟩
  exact ⟨S,a,v,fun D g ↦ by_contradiction fun e ↦ g.2 (z (j := D) ⟨g.1.trans a,e⟩ g.1)⟩

lemma blocker (e : i ∈ Block u F T) :
    ∃ D ∈ critical u F T, D ⊆ insert i T := by
  obtain ⟨D,d,h⟩ := circuit (show ¬ supports u F (insert i T) from e)
  exact ⟨D,⟨h,i,fun l v ↦ (mem_insert_iff.mp (d v.1)).resolve_left v.2⟩,d⟩

/-- A single purely combinatorial test, with no allocations quantified
in the exchange conclusion. -/
lemma pivot_iff (t : supports u F T) (h : j ∈ T) :
    Pivot u F T j ↔ ∀ D ∈ critical u F T, j ∈ D := by
  refine ⟨fun p _ d ↦ p.inter d,fun x ↦ ⟨h,?_⟩⟩
  intro i
  by_contra n
  obtain ⟨D,d,c⟩ := circuit n
  have g : D ∈ critical u F T := ⟨c,i,fun _ a ↦ ((mem_insert_iff.mp (d a.1)).resolve_left a.2).1⟩
  have e : j ∈ insert i (T \ {j}) := d (x _ g)
  rcases e with rfl|a
  · exact c.bad (smaller t (d.trans (insert_subset h sdiff_subset)))
  exact a.2 rfl


variable [Finite G]

/-- If a set D in a group is allowed to stay at the floor,
at most |D| items can be free. At equality every subset of that size
can be promoted, with no reference to the choice of items. -/
theorem replace_group (hu : ∀ i, StrictMono (u i)) (h : (Block u F T).Nonempty)
    (w : Feasible W) (m : Meets u F W)
    (g : Improves u F W (T \ D)) (s : D.ncard ≤ (Free W).ncard) :
    (Free W).ncard = D.ncard ∧
    (∀ Q : Set I, Q.ncard ≤ D.ncard → supports u F ((T \ D) ∪ Q)) ∧
    (∀ i ∈ D ∪ Block u F T, u i (W i) = u i (F i)) := by
  have extendQ (Q : Set I) (q : Q.ncard ≤ (Free W).ncard) :
      ∃ X, Feasible X ∧ Meets u W X ∧ Meets u F X ∧ Improves u F X ((T \ D) ∪ Q) := by
    obtain ⟨X,x,f,b,_⟩ := boost w hu Q q
    exact ⟨X,x,f,fun i ↦ (m i).trans (f i),fun i v ↦ v.elim
      (fun e ↦ (g i e).trans_le (f i)) (fun e ↦ (m i).trans_lt (b i e))⟩
  obtain ⟨i,b⟩ := h
  have n : (Free W).ncard = D.ncard := by
    apply le_antisymm _ s
    by_contra! z
    obtain ⟨X,x,_,r,a⟩ := extendQ (insert i D) ((ncard_insert_le _ _).trans z)
    apply b (smaller ⟨X,x,r,a⟩ _)
    grind
  have e (Q : Set I) (q : Q.ncard ≤ D.ncard) : supports u F ((T \ D) ∪ Q) := by
    obtain ⟨X,x,_,r,a⟩ := extendQ Q (q.trans s)
    exact ⟨X,x,r,a⟩
  refine ⟨n,e,?_⟩
  intro l v
  have base : T ⊆ (T \ D) ∪ D := by grind
  rcases v with c|c
  · apply le_antisymm _ (m l)
    apply le_of_not_gt
    intro y
    have a : (insert i (D \ {l})).ncard ≤ D.ncard := by
      have p := ncard_insert_le i (D \ {l})
      have t := (ncard_pos (by toFinite_tac)).mpr (show D.Nonempty from ⟨l,c⟩)
      rw [ncard_sdiff_singleton_of_mem c] at p
      omega
    obtain ⟨X,x,u',r,t⟩ := extendQ _ (a.trans s)
    apply b
    refine ⟨X,x,r,?_⟩
    intro j jv
    by_cases jh : j = l
    · subst j; exact y.trans_le (u' l)
    exact t j (by grind)
  obtain ⟨X,x,f,r,t⟩ := extendQ _ s
  have z := block_exact c x r fun j v ↦ t j (base v)
  exact le_antisymm ((f l).trans z.le) (m l)

theorem intersection [Nonempty I] (hu : ∀ i, StrictMono (u i)) (pos : positive E b)
    (r : Step u E b F F) (n : ¬ clear u E F)
    (s : supports u F T) (d : (critical u F T).Nonempty) :
    ∃ j ∈ T, ∀ D ∈ critical u F T, j ∈ D := by
  obtain ⟨D,a,i,z⟩ := d
  obtain ⟨_,j,_,_,_,_,_,_,p,_⟩ := pivot hu pos r n s ⟨i,a.block z⟩
  exact ⟨j,p.1,fun _ v ↦ p.inter v⟩

theorem solve_empty [Nonempty I] (hu : ∀ i, StrictMono (u i)) {K : I → ℕ}
    (v : Valid u K E) (pos : positive E b) (r : Step u E b F F)
    (s : supports u F T) (d : (critical u F T).Nonempty)
    (e : ∀ j ∈ T, ∃ D ∈ critical u F T, j ∉ D) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧ BudgetEF K u Y := by
  apply clear.good _ v
  by_contra n
  obtain ⟨j,h,z⟩ := intersection hu pos r n s d
  obtain ⟨D,l,f⟩ := e j h
  exact f (z D l)

end FairMany.Raise
