module

public import LeanSmallProblems.FairCollisions

/-! Critical utility thresholds for arbitrary partial reallocations. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {L U T : I → Set (Set G)} {W Y : I → Set G} {i : I}

/-- A threshold family respects indifferences as well as strict gains. -/
def Upper (u : I → Set G → R) (T : I → Set (Set G)) :=
  ∀ i A B, A ∈ T i → u i A ≤ u i B → B ∈ T i

def Attain (T : I → Set (Set G)) := ∃ W, Feasible W ∧ ∀ i, W i ∈ T i

def CriticalAgents (L T : I → Set (Set G)) := {i | ∃ A ∈ L i, A ∉ T i}

/-- A single frontier, with a separate optimal allocation witnessing
each indispensable coordinate. -/
structure Frontier (u : I → Set G → R) (L U T : I → Set (Set G)) : Prop where
  upper : Upper u T
  lo : T ≤ L
  hi : U ≤ T
  impossible : ¬ Attain T
  witness : ∀ i ∈ CriticalAgents L T, ∃ Y, Partitioned Y ∧ Efficient u Y ∧
    Y i ∈ L i ∧ (∀ j, j ≠ i → Y j ∈ T j) ∧
    ∀ B, B ∈ T i ↔ u i (Y i) < u i B

variable [Finite I] [Finite G] [Nonempty I]

theorem frontier_exists (hu : ∀ i, StrictMono (u i))
    (low : Upper u L) (high : Upper u U) (inc : U ≤ L) (no : ¬ Attain U) :
    ∃ T, Frontier u L U T := by
  classical
  let D := {T | Upper u T ∧ T ≤ L ∧ U ≤ T ∧ ¬ Attain T}
  obtain ⟨T,⟨up,a,b,n⟩,mx⟩ := Set.Finite.exists_maximalFor id D
    (by toFinite_tac) ⟨U,high,inc,le_rfl,no⟩
  refine ⟨T,up,a,b,n,?_⟩
  rintro i ⟨A,l,h⟩
  obtain ⟨B,⟨lb,hb⟩,best⟩ := Set.Finite.exists_maximalFor (u i) (L i \ T i)
    (by toFinite_tac) ⟨A,l,h⟩
  have cut (C) : C ∈ T i ↔ u i B < u i C := by
    refine ⟨fun t ↦ lt_of_not_ge fun g ↦ hb (up _ _ _ t g),fun g ↦ ?_⟩
    by_contra p
    exact g.not_ge (best ⟨low i B C lb g.le,p⟩ g.le)
  let V j := {C | C ∈ T j ∨ j = i ∧ u j B ≤ u j C}
  have sub : T ≤ V := fun _ _ ht ↦ .inl ht
  have yes : Attain V := by
    by_contra f
    have vt : V ≤ T := by
      refine mx (j := V) ⟨?_,?_,b.trans sub,f⟩ sub
      · rintro j C E (t|⟨e,w⟩) g
        · exact .inl (up j C E t g)
        exact .inr ⟨e,w.trans g⟩
      rintro j C (t|⟨rfl,w⟩)
      · exact a _ t
      exact low _ _ _ lb w
    exact hb (vt i (show B ∈ V i from .inr ⟨rfl,le_rfl⟩))
  obtain ⟨W,hw,v⟩ := yes
  obtain ⟨Y,hy,full,po,g⟩ := extend hu hw
  have off (j) (e : j ≠ i) : Y j ∈ T j :=
    up j _ _ ((v j).resolve_right fun w ↦ e w.1) (g j)
  have z : Y i ∉ T i := fun p ↦ n ⟨Y,hy,fun j ↦ by
    by_cases e : j = i
    · rwa [e]
    exact off j e⟩
  have le : u i B ≤ u i (Y i) :=
    ((v i).elim (fun t ↦ ((cut _).mp t).le) And.right).trans (g i)
  have eq := le_antisymm le (le_of_not_gt fun w ↦ z ((cut _).mpr w))
  exact ⟨Y,⟨hy,full⟩,po,low _ _ _ lb le,off,fun C ↦ by rw [← eq,cut]⟩


omit [Finite I] [Finite G] [Nonempty I] in
theorem Frontier.block (f : Frontier u L U T) (hw : Feasible W)
    (base : ∀ j, W j ∈ L j) :
    ∃ i ∈ CriticalAgents L T, W i ∉ T i := by
  by_contra! h
  exact f.impossible ⟨W,hw,fun i ↦ by
    by_contra n
    exact n (h i ⟨W i,base i,n⟩)⟩

omit [Nonempty I] in
/-- The smallest set supporting a shortage across *all* baseline
allocations and disjoint menus is exactly the set of critical agents. -/
theorem Frontier.hall_iff (f : Frontier u L U T) (D : Set I) :
    CriticalAgents L T ⊆ D ↔
      ∀ W, Feasible W → (∀ i, W i ∈ L i) →
        ∀ B : Set G → Set G, (∀ x, B x ⊆ Free W) → Feasible B →
          ∃ A ⊆ D ∩ {i | W i ∉ T i},
            (Neighbors (fun i x ↦ W i ∪ B x ∈ T i) A).ncard < A.ncard := by
  constructor
  · intro inc X hx base B stock dis
    by_contra! hall
    refine f.impossible (supplement_thresholds hx stock dis ?_)
    intro A sub
    exact hall A (fun i a ↦ ⟨inc ⟨X i,base i,sub a⟩,sub a⟩)
  intro all i a
  obtain ⟨X,hx,_,b,t,_⟩ := f.witness i a
  have base (j) : X j ∈ L j := by
    by_cases e : j = i
    · rwa [e]
    exact f.lo _ (t j e)
  obtain ⟨A,sub,c⟩ := all X hx.1 base (fun _ ↦ ∅) (fun _ ↦ empty_subset _) (by simp [Feasible])
  obtain ⟨j,y⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt c)
  have e : j = i := by_contradiction fun h ↦ (sub y).2 (t j h)
  exact e ▸ (sub y).1

omit [Finite I] [Finite G] [Nonempty I] in
/-- Even a completely different allocation at the same boundary
cannot leave a good unassigned. -/
theorem Frontier.exhaust (f : Frontier u L U T) (hu : ∀ i, StrictMono (u i))
    (hw : Feasible W) (off : ∀ j, j ≠ i → W j ∈ T j)
    (gain : ∀ B, u i (W i) < u i B → B ∈ T i) : Partitioned W := by
  classical
  refine ⟨hw,fun x ↦ ?_⟩
  by_contra! none
  let X j := if j = i then insert x (W j) else W j
  apply f.impossible
  refine ⟨X,?_,?_⟩
  · intro j l y a b
    by_cases e : y = x
    · subst y
      have p : j = i := by_contradiction fun h ↦ none j (by simpa [X,h] using a)
      have q : l = i := by_contradiction fun h ↦ none l (by simpa [X,h] using b)
      exact p.trans q.symm
    have incl (l) (p : y ∈ X l) : y ∈ W l := by
      by_cases h : l = i <;> simpa [X,h,e] using p
    exact hw (incl j a) (incl l b)
  intro j
  by_cases e : j = i
  · subst j
    simpa [X] using gain _ (hu i (ssubset_insert (none i)))
  simpa [X,e] using off j e

omit [Finite I] [Finite G] [Nonempty I] in
theorem Frontier.essential (f : Frontier u L U T) (hu : ∀ i, StrictMono (u i))
    (hw : Feasible W) (off : ∀ j, j ≠ i → W j ∈ T j)
    (cut : ∀ B, B ∈ T i ↔ u i (W i) < u i B) :
    ∀ j A, A ⊂ W j → A ∉ T j := by
  classical
  intro j A sub t
  have ne : j ≠ i := by
    rintro rfl
    exact ((cut _).mp t).not_ge (hu _ sub).le
  let X l := if l = j then A else W l
  have inc (l) : X l ⊆ W l := by
    unfold X; split
    · subst l; exact sub.1
    exact Subset.rfl
  have hx : Feasible X := fun _ _ _ a b ↦ hw (inc _ a) (inc _ b)
  have g (l) (e : l ≠ i) : X l ∈ T l := by
    by_cases h : l = j
    · subst l; simpa [X] using t
    simpa [X,h] using off l e
  have full := f.exhaust hu hx g (fun B h ↦ (cut B).mpr (by simpa [X,ne.symm] using h))
  obtain ⟨x,a,b⟩ := not_subset.mp sub.2
  obtain ⟨l,c⟩ := full.2 x
  have e := hw (inc l c) a
  subst l
  exact b (by simpa [X] using c)

end FairMany.Growing
