module

public import LeanSmallProblems.FairLiftSpare

/-! Joint alternatives for all finite populations, with personal
budgets and assignment-specific reserves. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y : I → Set G} {E : Policy I G} {b : Stock I G}
  {A S : Set I} {j i l : I} {K : I → ℕ}

lemma Spare.axes (w : Spare u F H S {i,j} i j W) (c : Lock u E F S {i,j} H)
    (n : ¬ supports u F S) (y : Feasible Y) (m : Meets u W Y) :
    high u W Y ⊆ {i} ∨ high u W Y ⊆ {j} ∨ high u W Y ⊆ others i j := by
  by_cases a : u i (W i) < u i (Y i)
  · have p := w.point c y m a
    left
    intro l v
    by_contra d
    have t : l ∉ ({i,j} : Set I) := by
      rintro (z|z)
      · exact d z
      have : l = j := z
      subst l
      exact (lt_irrefl (u j (W j))) (by
        conv => rhs; rw [w.endLow,← p.base n]
        exact v)
    exact (w.freeze c y m t v).1.not_gt (w.low ▸ a)
  by_cases z : u j (W j) < u j (Y j)
  · have p := w.flip.point c y m z
    right; left
    intro l v
    by_contra d
    have t : l ∉ ({i,j} : Set I) := by
      rintro (e|e)
      · subst l; exact a v
      exact d e
    exact (w.freeze c y m t v).2.not_gt (w.endLow ▸ z)
  right; right
  intro l v
  exact (other _).mpr ⟨fun t ↦ a (t ▸ v),fun t ↦ z (t ▸ v)⟩

variable [Finite I] [Finite G]

theorem Spare.exact (w : Spare u F H S {i,j} i j W) (c : Lock u E F S {i,j} H)
    (g : Game u E b F S) (hu : ∀ i, StrictMono (u i)) (y : Feasible Y)
    (m : Meets u W Y) (s : 0 < (Free Y).ncard) :
    (Free Y).ncard = 1 ∧ ∀ l, u l (Y l) = u l (W l) := by
  have t : Meets u F Y := fun l ↦ (w.pay l).trans (m l)
  have h : Improves u F Y ((S \ {i}) \ {j}) :=
    fun l p ↦ (w.above l p).trans_le (m l)
  have d : i ∈ Block u F (S \ {i}) := g.stop.block Subset.rfl
  obtain ⟨_,z,r,q⟩ := spend hu d y t h s
  have o : Outside u {i,j} H Y := fun l e ↦ (w.fixed l e).symm.trans_le (m l)
  refine ⟨r,fun l ↦ ?_⟩
  by_cases a : l ∈ ({i,j} : Set I)
  · rcases a with rfl|a
    · exact q.trans w.low.symm
    have : l = j := a
    subst l; exact z.trans w.endLow.symm
  exact (c.rigid hu w.last y t o h s l a).trans (w.fixed l a).symm

variable [Nonempty I]

theorem reduce (hu : ∀ i, StrictMono (u i)) (pos : positive E b)
    (a : Ready u E b F) (n : ¬ clear u E F) (d : ¬ supports u F S) :
    ∃ T ⊆ S, ∃ A H, Game u E b F T ∧ Lock u E F T A H ∧
      ∃ i ∈ A, ∃ j ∈ A, i ≠ j := by
  obtain ⟨T,t,p⟩ := circuit d
  have e : T.Nonempty := by
    by_contra! z
    obtain ⟨X,x,m⟩ := a.1
    exact p.bad ⟨X,x,m,by simp [Improves,z]⟩
  have g : Game u E b F T := ⟨p,a.2,pos,n⟩
  obtain ⟨A,H,c⟩ := g.lock hu e
  exact ⟨T,t,A,H,g,c,c.two hu g⟩

/-- In the two-person case the same W works for the whole family of
outside beneficiaries. Both PO states at the ends can be chosen at
the corresponding maximum, and there must be a third claimant. -/
theorem pair (hu : ∀ i, StrictMono (u i)) (c : Lock u E F S {i,j} H)
    (g : Game u E b F S) (v : Valid u K E)
    (live : ∀ l, u l ∅ < u l (F l)) (p : 0 < K i) (q : 0 < K j)
    (m : Nat.card G ≤ Nat.card I + K i + K j) :
    ∃ W X Y, Spare u F H S {i,j} i j W ∧
      Point u F S {i,j} H j X ∧ OwnerRow u (K i) F i 1 X ∧
      Point u F S {i,j} H i Y ∧ OwnerRow u (K j) F j 1 Y ∧
      (∀ l Z, Point u F S {i,j} H l Z →
        u i (Z i) ≤ u i (X i) ∧ u j (Z j) ≤ u j (Y j)) ∧
      (Third u K i j X ∨ Third u K j i Y) ∧
      ∀ l ∈ others i j, ∃ Z, Partitioned Z ∧ Efficient u Z ∧ Meets u W Z ∧
        u l (W l) < u l (Z l) ∧ u i (Z i) = u i (F i) ∧ u j (Z j) = u j (F j) ∧
        (E Z).Nonempty ∧ E Z ⊆ others i j := by
  obtain ⟨l,X,x,o,a,h⟩ := c.top hu g v (show i ∈ ({i,j} : Set I) by simp)
  obtain ⟨r,Y,y,u',d,t⟩ := c.top hu g v (show j ∈ ({i,j} : Set I) by simp)
  have el : l = j := by
    rcases x.inside with z|z
    · exact False.elim ((g.grant hu x.toState o.po a).2.1.2 (Eq.symm z))
    exact z
  have er : r = i := by
    rcases y.inside with z|z
    · exact z
    exact False.elim ((g.grant hu y.toState u'.po d).2.1.2 (Eq.symm (mem_singleton_iff.mp z)))
  subst l; subst r
  obtain ⟨W,w,_⟩ := c.spare hu g y u'.po d
  exact ⟨W,X,Y,w,x,o,y,u',fun l Z z ↦ ⟨h l Z z,t l Z z⟩,
    c.third hu g v live p q m x o.po y u'.po,fun _ e ↦ w.give c hu g e⟩

end FairMany.Raise
