module

public import LeanSmallProblems.FairLiftThird

/-! The same partial allocation has a spare item for *any* member of
the market. Raising an outsider at this allocation freezes both ends
of the transition. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {E : Policy I G} {b : Stock I G}
  {A S : Set I} {j i l : I} {K : I → ℕ}

structure Spare (u : I → Set G → R) (F H : I → Set G) (S A : Set I) (i j : I)
    (W : I → Set G) : Prop where
  first : i ∈ A
  last : j ∈ A
  ne : i ≠ j
  feasible : Feasible W
  pay : Meets u F W
  above : Improves u F W ((S \ {i}) \ {j})
  one : (Free W).ncard = 1
  low : u i (W i) = u i (F i)
  endLow : u j (W j) = u j (F j)
  fixed : ∀ l ∉ A, u l (W l) = u l (H l)

lemma Spare.flip (w : Spare u F H S A i j W) : Spare u F H S A j i W := by
  refine ⟨w.last,w.first,w.ne.symm,w.feasible,w.pay,?_,w.one,w.endLow,w.low,w.fixed⟩
  exact fun l h ↦ w.above l ⟨⟨h.1.1,h.2⟩,h.1.2⟩

lemma Spare.point (w : Spare u F H S A i j W) (c : Lock u E F S A H)
    (y : Feasible Y) (g : Meets u W Y) (a : u i (W i) < u i (Y i)) :
    Point u F S A H j Y := by
  refine ⟨⟨c.sub w.last,y,fun l ↦ (w.pay l).trans (g l),?_⟩,w.last,
    fun l h ↦ (w.fixed l h).symm.trans_le (g l)⟩
  intro l v
  by_cases t : l = i
  · rw [t]; exact (w.pay i).trans_lt a
  exact (w.above l ⟨⟨v.1,t⟩,v.2⟩).trans_le (g l)

theorem Spare.freeze (w : Spare u F H S A i j W) (c : Lock u E F S A H)
    (y : Feasible Y) (g : Meets u W Y)
    (d : l ∉ A) (h : u l (W l) < u l (Y l)) :
    u i (Y i) = u i (F i) ∧ u j (Y j) = u j (F j) := by
  have stop {r} (x : Point u F S A H r Y) : False :=
    h.ne ((w.fixed l d).trans (c.fixed x l d).symm)
  exact ⟨(le_antisymm (le_of_not_gt fun a ↦ stop (w.point c y g a)) (g i)).trans w.low,
    (le_antisymm (le_of_not_gt fun a ↦ stop (w.flip.point c y g a)) (g j)).trans w.endLow⟩

variable [Finite I] [Finite G]

lemma Lock.spare (c : Lock u E F S A H) (hu : ∀ i, StrictMono (u i))
    (g : Game u E b F S) (x : Point u F S A H i X) (p : Efficient u X) (e : j ∈ E X) :
    ∃ W, Spare u F H S A i j W ∧ ∀ l, l ≠ j → u l (X l) ≤ u l (W l) := by
  obtain ⟨_,a,W,w⟩ := g.grant hu x.toState p e
  have d := c.stay x p e
  have o : Outside u A H W := fun l t ↦ (x.out l t).trans (w.holds _ fun v ↦ t (v.symm ▸ d))
  exact ⟨W,⟨x.inside,d,Ne.symm (show j ≠ i from a.2),w.feasible,w.pay,w.high,w.spare,
    w.level i (g.stop.block Subset.rfl),w.drop,c.rigid hu d w.feasible w.pay o w.high
      (by rw [w.spare]; decide)⟩,w.holds⟩

lemma hot (hu : ∀ i, StrictMono (u i)) (r : Step u E b F F) (pos : positive E b)
    (x : Partitioned X) (p : Efficient u X) (m : Meets u F X) (e : i ∈ E X) :
    u i (F i) < u i (X i) := by
  obtain ⟨W,w,h⟩ := r i X x p m e
  obtain ⟨Y,y,t,g,_⟩ := boost w.1 hu {i} (by
    rw [ncard_singleton]; exact (pos X i e).trans_le w.2.1)
  by_contra! z
  have d (l) : u l (X l) ≤ u l (Y l) := by
    by_cases q : l = i
    · subst l; exact ((z.trans h).trans (t _))
    exact (w.2.2 l q).trans (t _)
  exact ((z.trans h).trans_lt (g i rfl)).not_ge (p Y y d i)

variable [Nonempty I]

theorem Spare.give (w : Spare u F H S A i j W) (c : Lock u E F S A H)
    (hu : ∀ i, StrictMono (u i)) (g : Game u E b F S) (d : l ∉ A) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Meets u W Y ∧ u l (W l) < u l (Y l) ∧
      u i (Y i) = u i (F i) ∧ u j (Y j) = u j (F j) ∧ (E Y).Nonempty ∧
      E Y ⊆ others i j := by
  obtain ⟨Z,z,v,t,_⟩ := boost w.feasible hu {l} (by rw [w.one,ncard_singleton])
  obtain ⟨Y,y,a,p,r⟩ := extend hu z
  have m : Meets u W Y := fun l ↦ (v l).trans (r l)
  have f : Meets u F Y := fun l ↦ (w.pay l).trans (m l)
  have s := (t l rfl).trans_le (r _)
  obtain ⟨a₁,a₂⟩ := w.freeze c y m d s
  have n : (E Y).Nonempty := by_contradiction fun e ↦
    g.fail ⟨Y,⟨y,a⟩,p,f,not_nonempty_iff_eq_empty.mp e⟩
  refine ⟨Y,⟨y,a⟩,p,m,s,a₁,a₂,n,?_⟩
  intro q e
  have h := hot hu g.reset g.positive ⟨y,a⟩ p f e
  exact (other _).mpr ⟨fun v ↦ h.ne' (by rwa [v]),fun v ↦ h.ne' (by rwa [v])⟩

end FairMany.Raise
