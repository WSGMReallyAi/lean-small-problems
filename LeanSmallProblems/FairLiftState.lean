module

public import LeanSmallProblems.FairLiftCircuit

/-! At a minimally impossible request, one missing coordinate can be
replaced by any active owner. Neither the starting agent nor anyone
outside the group can be active. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {D S T : Set I} {j i : I} {K : I → ℕ}

structure State (u : I → Set G → R) (F : I → Set G) (S : Set I) (i : I)
    (X : I → Set G) : Prop where
  member : i ∈ S
  feasible : Feasible X
  pay : Meets u F X
  up : Improves u F X (S \ {i})

structure Game (u : I → Set G → R) (E : Policy I G) (b : Stock I G)
    (F : I → Set G) (S : Set I) : Prop where
  stop : Circuit u F S
  reset : Step u E b F F
  positive : Ladder.positive E b
  fail : ¬ clear u E F

lemma State.base (a : State u F S i X) (n : ¬ supports u F S) : u i (X i) = u i (F i) :=
  block_exact ((show i ∈ Block u F (S \ {i}) from
    fun h ↦ n (smaller h (by grind)))) a.feasible a.pay a.up

lemma State.at (a : State u F S i X) (s : State u F S j X)
    (n : ¬ supports u F S) : i = j := by
  by_contra h
  exact (s.up i ⟨a.member,h⟩).ne' (a.base n)

lemma State.mono (a : State u F S i X) (y : Feasible Y) (h : Meets u X Y) :
    State u F S i Y :=
  ⟨a.member,y,fun l ↦ (a.pay l).trans (h l),fun l d ↦ (a.up l d).trans_le (h l)⟩

lemma Game.active (g : Game u E b F S) (a : State u F S i X) (x : Partitioned X)
    (p : Efficient u X) : (E X).Nonempty :=
  by_contradiction fun n ↦ g.fail ⟨X,x,p,a.pay,not_nonempty_iff_eq_empty.mp n⟩

variable [Finite I] [Finite G]

lemma State.full (a : State u F S i X) (hu : ∀ i, StrictMono (u i))
    (c : Circuit u F S) : Partitioned X := by
  refine ⟨a.feasible,fun z ↦ ?_⟩
  by_contra! n
  have h : z ∈ Free X := n
  rw [block_spent hu (c.block (T := S \ {i}) Subset.rfl) a.feasible a.pay a.up] at h
  exact h

lemma Game.grant (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (a : State u F S i X)
    (p : Efficient u X) (e : j ∈ E X) :
    b X j = 1 ∧ j ∈ S \ {i} ∧ ∃ W, Release u F X (S \ {i}) j W := by
  obtain ⟨z,q,h⟩ := release hu g.positive g.reset (a.full hu g.stop) p a.pay a.up
    ⟨i,g.stop.block Subset.rfl⟩ e
  exact ⟨z,q.1,h⟩

lemma Game.owner (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (a : State u F S i X) (p : Efficient u X) (e : j ∈ E X) : OwnerRow u (K j) F j 1 X :=
  row hu v (a.full hu g.stop) p a.pay a.up ⟨i,g.stop.block Subset.rfl⟩ e

variable [Nonempty I]

lemma complete (hu : ∀ i, StrictMono (u i)) (a : State u F S i X) :
    ∃ Y, State u F S i Y ∧ Efficient u Y ∧ Meets u X Y := by
  obtain ⟨Y,y,_,p,h⟩ := extend hu a.feasible
  exact ⟨Y,a.mono y h,p,h⟩

lemma Game.enter (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (e : i ∈ S) :
    ∃ X, State u F S i X ∧ Efficient u X := by
  obtain ⟨W,w,m,h⟩ := g.stop.remove e
  obtain ⟨Y,y,p,_⟩ := complete hu (show State u F S i W from ⟨e,w,m,h⟩)
  exact ⟨Y,y,p⟩

lemma replace (hu : ∀ i, StrictMono (u i)) (a : State u F S i X) (e : j ∈ S)
    (w : Feasible W) (m : Meets u F W) (h : ∀ l, l ≠ j → u l (X l) ≤ u l (W l))
    (f : 0 < (Free W).ncard) :
    ∃ Y, State u F S j Y ∧ Efficient u Y ∧ Meets u W Y := by
  obtain ⟨Z,z,v,t,_⟩ := boost w hu {i} (by rwa [ncard_singleton])
  have q : State u F S j Z := by
    refine ⟨e,z,fun l ↦ (m l).trans (v l),?_⟩
    intro l d
    by_cases y : l = i
    · rw [y]; exact (m i).trans_lt (t i rfl)
    exact ((a.up l ⟨d.1,y⟩).trans_le (h l d.2)).trans_le (v l)
  obtain ⟨Y,l,p,r⟩ := complete hu q
  exact ⟨Y,l,p,fun l ↦ (v l).trans (r l)⟩

theorem Game.switch (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (a : State u F S i X)
    (p : Efficient u X) (e : j ∈ E X) :
    j ∈ S \ {i} ∧ ∃ Y, State u F S j Y ∧ Efficient u Y ∧
      ∀ l, l ≠ j → u l (X l) ≤ u l (Y l) := by
  obtain ⟨_,d,W,w⟩ := g.grant hu a p e
  obtain ⟨Y,y,q,t⟩ := replace hu a d.1 w.feasible w.pay w.holds (by rw [w.spare]; decide)
  exact ⟨d,Y,y,q,fun l z ↦ (w.holds l z).trans (t l)⟩

end FairMany.Raise
