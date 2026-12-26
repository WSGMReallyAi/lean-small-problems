module

public import LeanSmallProblems.FairTariffColour

/-! Pay both owners in the other person's goods. The unassigned
part of each proposal is recycled in the second assignment. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain

lemma Stable.symm (t : Stable X W i j D) : Stable W X j i D :=
  fun _ _ _ a b g h ↦ (t b a h g).symm

lemma Stable.compl (t : Stable X W i j D) : Stable X W i j Dᶜ :=
  fun _ _ _ a b g h ↦ not_congr (t a b g h)

lemma from_side (w : Feasible W) (d : j ∉ D) :
    X i ∩ Items W D ⊆ Offer X W i j D := by
  rintro _ ⟨a,l,t,b⟩
  refine ⟨a,fun y ↦ (d (w b y ▸ t)).elim,fun r _ h v ↦ ?_⟩
  exact d (v.mpr (w b h ▸ t))

lemma from_common (w : Feasible W) (d : Same D i j) :
    X i ∩ W j ⊆ Offer X W i j D := by
  rintro _ ⟨a,b⟩
  exact ⟨a,fun _ ↦ d,fun l n h ↦ (n (w h b)).elim⟩

lemma Divide.stable (c : Divide W X i j D) (w : Feasible W) (x : Feasible X) :
    Stable X W i j D := by
  intro l r z _ _ a b
  constructor
  · intro p
    obtain ⟨m,g,h⟩ := show z ∈ Items W D from c.pool.symm ▸
      (show z ∈ Items X D from ⟨l,p,a⟩)
    exact w h b ▸ g
  intro p
  obtain ⟨m,g,h⟩ := show z ∈ Items X D from c.pool ▸
    (show z ∈ Items W D from ⟨r,p,b⟩)
  exact x h a ▸ g

lemma Divide.all_offered (c : Divide W X i j D) (w : Partitioned W) (x : Partitioned X) :
    X i ⊆ Offer X W i j D ∧ W j ⊆ Offer W X j i D := by
  refine ⟨fun z h ↦ from_side w.1 c.right ⟨h,?_⟩,
    fun z h ↦ ?_⟩
  · rw [c.pool]
    exact ⟨i,c.left,h⟩
  obtain ⟨r,a⟩ := x.2 z
  have d : r ∉ D := fun t ↦ disjoint_left.mp (c.separate w.1) ⟨r,t,a⟩ ⟨j,c.right,h⟩
  refine ⟨h,fun b ↦ (d (x.1 b a ▸ c.left)).elim,fun l _ u g ↦ ?_⟩
  exact d (x.1 u a ▸ g.mp c.left)

variable [Fintype I] [Finite G]

theorem Table.exchange (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (t : Stable (V i) (V j) i j D)
    (h : A ⊆ Offer (V i) (V j) i j D) (g : B ⊆ Offer (V j) (V i) j i D)
    (a : u j (F j) < u j A) (b : u i (F i) < u i B) :
    A = V i i ∧ B = V j j := by
  have z := c.replace hu a b (stable_fit (c.family.rows i).1.1 (c.family.rows j).1.1 t h g)
  have f := h.trans offer_sub
  have e := g.trans offer_sub
  have := ncard_le_ncard f
  have := ncard_le_ncard e
  exact ⟨eq_of_subset_of_ncard_le f (by omega),eq_of_subset_of_ncard_le e (by omega)⟩

theorem Table.no_large_gates (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (a : Scale.Claim u (V i) k j i A) (b : Scale.Claim u (V j) d i j B)
    (m : Nat.card G ≤ Nat.card I + k + d) (e : 0 < k + d) :
    (Gate (V j) (V i) i {j}).ncard ≤ k ∨ (Gate (V i) (V j) j {i}).ncard ≤ d := by
  by_contra! g
  have x := (c.family.rows i).1
  have w := (c.family.rows j).1
  obtain ⟨_,_,_,l⟩ := divide w x (Axis.positive c.family.live (c.family.base j))
    (Axis.positive c.family.live (c.family.base i)) (a.ne hu).symm m g.1 g.2
  obtain ⟨f,h⟩ := Divide.all_offered l w x
  obtain ⟨r,t⟩ := c.exchange hu (Divide.stable l w.1 x.1) (a.sub.trans f) (b.sub.trans h)
    ((c.family.base i j).trans_lt a.want) ((c.family.base j i).trans_lt b.want)
  have p := a.count
  have q := b.count
  rw [r] at p
  rw [t] at q
  omega

end FairMany.Tariff
