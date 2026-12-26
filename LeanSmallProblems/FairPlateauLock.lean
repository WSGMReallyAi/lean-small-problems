module

public import LeanSmallProblems.FairPlateauColour

/-! Thresholds on the original ordinal scale. At a locked row, keeping
all its strict coordinates strict over the common floor and meeting
the floor elsewhere already forces one designated coordinate to be
at equality. All other actual utility levels may change. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}


def Keeps (u : I → Set G → R) (F X Y : I → Set G) :=
  ∀ i, u i (X i) ≤ u i (Y i) ∨ u i (F i) < u i (Y i)

structure Lock (u : I → Set G → R) (F X : I → Set G) (q : I) : Prop where
  part : Partitioned X
  po : Efficient u X
  base : Meets u F X
  tie : u q (X q) = u q (F q)
  stop : ∀ Y, Feasible Y → Keeps u F X Y → u q (Y q) ≤ u q (F q)

lemma Keeps.meets (p : Keeps u F X Y) (b : Meets u F X) : Meets u F Y :=
  fun i ↦ (p i).elim (fun r ↦ (b i).trans r) LT.lt.le

theorem keep_iff (x : Meets u F X) :
    Keeps u F X Y ↔ Meets u F Y ∧
      ∀ j, u j (F j) < u j (X j) → u j (F j) < u j (Y j) := by
  refine ⟨fun p ↦ ⟨p.meets x,fun j h ↦ (p j).elim (fun t ↦ h.trans_le t) id⟩,?_⟩
  rintro ⟨b,g⟩ j
  rcases (x j).eq_or_lt with e|s
  · exact Or.inl (e.ge.trans (b j))
  exact Or.inr (g j s)

variable [Finite G]

theorem Opt.distance (o : Opt u L v X b) (p : Opt u L w Y d) (z : 0 < r)
    (l : ∀ i, v i < w i + r) : b < d + r := by
  have g : ∀ i, cost u L v i (Y i) ≤ d + r - 1 := by
    intro i
    have a := p.low i
    have := l i
    unfold cost at *
    omega
  have := o.min p.part.1 p.live g
  omega

theorem Opt.buffer (o : Opt u L v X b) (p : Opt u L w Y d)
    (z : 0 < r) (e : 2 * r ≤ L) (l : ∀ i, v i < w i + r) (m : ∀ i, w i < v i + r)
    (s : u i (Y i) < u i A) : cost u L v i A < b := by
  have := p.distance o z m
  have a := (step (w := w) (L := L) s).trans (p.low i)
  have := l i
  unfold cost at *
  omega

omit [Finite G] in
theorem Opt.lock (o : Opt u L w X b) (p : Meets u F X) (e : Live u F)
    (c : ∀ i A, u i (F i) < u i A → cost u L w i A < b)
    (m : q ∈ High u L w X b) : Lock u F X q := by
  have a : u q (X q) = u q (F q) :=
    le_antisymm (le_of_not_gt fun h ↦ (c _ _ h).ne m) (p q)
  refine ⟨o.part,o.po,p,a,?_⟩
  intro Y y h
  have t : Live u Y := fun i ↦ (e i).trans_le (h.meets p i)
  exact (o.best Y y t (fun i ↦ (h i).imp id (c i _)) q m).trans a.le

variable [Finite I]

theorem Lock.full (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (y : Feasible Y) (a : Keeps u F X Y) : Free Y = ∅ := by
  by_contra! f
  obtain ⟨Z,z,g,l,_⟩ := boost y hu {q} (by
    rw [ncard_singleton]
    exact (ncard_pos (by toFinite_tac)).mpr f)
  have c : Keeps u F X Z := fun i ↦ (a i).imp (fun b ↦ b.trans (g i))
    (fun b ↦ b.trans_le (g i))
  exact ((a.meets p.base q).trans_lt (l q rfl)).not_ge (p.stop _ z c)

theorem Lock.restrict (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (g : A ⊂ X i) :
    u i A ≤ u i (F i) ∧ u i A < u i (X i) := by
  refine ⟨le_of_not_gt fun f ↦ ?_,hu _ g⟩
  obtain ⟨Y,⟨y,h,a⟩,e⟩ := reflow_trim (u := u) (b := 1) p.part.1 g.1 (ncard_lt_ncard g)
  have t : Keeps u F X Y := by
    intro j
    by_cases v : j = i
    · exact Or.inr (by rwa [v,e])
    exact Or.inl (a j v)
  rw [p.full hu y t,ncard_empty] at h
  omega

end FairMany.Plateau
