module

public import LeanSmallProblems.FairLiftLock
public import LeanSmallProblems.FairLiftDepth

/-! Every possible handoff in the minimal group. A specified member
can own a failure at their best reachable value. Every owner row and
every release realizes the same outside utilities. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {A D S T : Set I} {j i : I} {K : I → ℕ}

lemma Lock.target (c : Lock u E F S A H) (x : Point u F S A H i X)
    (a : j ∈ A) (n : i ≠ j) :
    ∃ l Y, Point u F S A H l Y ∧ Efficient u Y ∧ j ∈ E Y ∧ u j (X j) ≤ u j (Y j) := by
  obtain ⟨l,_,Y,y,p,d,q,e,h,z⟩ := c.escape
    (D := A \ {j}) ⟨sdiff_subset,fun t ↦ (t a).2 rfl⟩ x ⟨x.inside,n⟩
  have eq : q = j := by_contradiction fun s ↦ z ⟨h,s⟩
  exact ⟨l,Y,y,p,eq ▸ e,d _ fun g ↦ g.2 rfl⟩

variable [Finite I] [Finite G] [Nonempty I]

theorem Lock.reach (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (a : j ∈ A) :
    ∃ i X, Point u F S A H i X ∧ Efficient u X ∧ j ∈ E X := by
  obtain ⟨l,W,w⟩ := c.start
  obtain ⟨X,x,p,_⟩ := w.complete hu
  by_cases n : l = j
  · obtain ⟨q,e⟩ := g.active x.toState (x.full hu g.stop) p
    obtain ⟨h,Y,y,_⟩ := c.shift hu g x p e
    obtain ⟨i,Z,z,t,d,_⟩ := c.target y a (by rw [← n]; exact h.2)
    exact ⟨i,Z,z,t,d⟩
  obtain ⟨i,Z,z,t,d,_⟩ := c.target x a n
  exact ⟨i,Z,z,t,d⟩

theorem Lock.hole (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (a : j ∈ A) :
    ∃ X, Point u F S A H j X ∧ Efficient u X := by
  obtain ⟨_,_,x,p,e⟩ := c.reach hu g a
  obtain ⟨_,Y,y,t,_⟩ := c.shift hu g x p e
  exact ⟨Y,y,t⟩

theorem Lock.two (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) : ∃ i ∈ A, ∃ j ∈ A, i ≠ j := by
  obtain ⟨i,_,w⟩ := c.start
  obtain ⟨X,x,p,_⟩ := w.complete hu
  obtain ⟨j,e⟩ := g.active x.toState (x.full hu g.stop) p
  have d := (c.shift hu g x p e).1
  exact ⟨j,d.1,i,w.inside,d.2⟩

theorem Lock.top (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (v : Valid u K E) (a : j ∈ A) :
    ∃ i X, Point u F S A H i X ∧ OwnerRow u (K j) F j 1 X ∧ j ∈ E X ∧
      ∀ l Y, Point u F S A H l Y → u j (Y j) ≤ u j (X j) := by
  obtain ⟨i,X,x,p,e⟩ := c.reach hu g a
  let Z := {W | ∃ l, Point u F S A H l W ∧ Efficient u W ∧ j ∈ E W}
  obtain ⟨Y,⟨l,y,q,h⟩,best⟩ := Set.Finite.exists_maximalFor (fun W ↦ u j (W j)) Z
    (by toFinite_tac) ⟨X,i,x,p,e⟩
  refine ⟨l,Y,y,g.owner hu v y.toState q h,h,?_⟩
  intro t W w
  by_cases s : t = j
  · subst t; rw [w.base g.stop.bad]; exact y.pay _
  obtain ⟨r,B,z,f,m,d⟩ := c.target w a s
  exact d.trans (le_of_not_gt fun n ↦ n.not_ge (best (j := B) ⟨r,z,f,m⟩ n.le))

omit [Nonempty I] in
theorem Lock.rigid (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (e : j ∈ A) (w : Feasible W) (m : Meets u F W) (o : Outside u A H W)
    (z : Improves u F W ((S \ {i}) \ {j})) (f : 0 < (Free W).ncard) :
    ∀ l ∉ A, u l (W l) = u l (H l) := by
  obtain ⟨Y,y,v,h,_⟩ := boost w hu {i} (by rwa [ncard_singleton])
  have t : Point u F S A H j Y := by
    refine ⟨⟨c.sub e,y,fun l ↦ (m l).trans (v l),?_⟩,e,
      fun l a ↦ (o l a).trans (v l)⟩
    intro l d
    by_cases a : l = i
    · rw [a]; exact (m i).trans_lt (h i rfl)
    exact (z l ⟨⟨d.1,a⟩,d.2⟩).trans_le (v l)
  exact fun l a ↦ le_antisymm ((v l).trans (c.fixed t l a).le) (o l a)

end FairMany.Raise
