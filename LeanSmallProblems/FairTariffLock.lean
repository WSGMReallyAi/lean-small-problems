module

public import LeanSmallProblems.FairTariffMain

/-! Each positive price of an unpaid premium pins that coordinate.
As a consequence all earlier restrictions on locked rows apply. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable [Fintype I]

lemma Price.nonnegative (c : Price u F v) (i : I) : 0 ≤ v i :=
  (c.range i).1

lemma Price.reduce (c : Price u F v) (x : Meets u F X) (t : Keeps u F X Y) (j : I) :
    charge u F v j (Y j) ≤ charge u F v j (X j) := by
  rcases (x j).eq_or_lt with d|d
  · rw [charge_eq d.symm]
    unfold charge
    split
    · exact le_rfl
    exact c.nonnegative _
  rw [charge_high d,charge_high (((keep_iff x).mp t).2 _ d)]

lemma Price.pin (c : Price u F v) (z : mass u F v X = 1)
    (x : Meets u F X) (t : Keeps u F X Y) (y : Feasible Y)
    (a : 0 < charge u F v q (X q)) : u q (Y q) ≤ u q (F q) := by
  by_contra! d
  have l : mass u F v Y < mass u F v X := by
    refine Finset.sum_lt_sum (fun j _ ↦ c.reduce x t j) ⟨q,Finset.mem_univ _,?_⟩
    rwa [charge_high d]
  exact l.not_ge (z.le.trans (c.bound _ y (t.meets x)))

lemma positive_entry (z : mass u F v X = 1) : ∃ q, 0 < charge u F v q (X q) := by
  by_contra! d
  have h : mass u F v X ≤ 0 := Finset.sum_nonpos fun j _ ↦ d j
  exact one_pos.not_ge (z.ge.trans h)

lemma Table.lock (c : Table u P F V v) (a : 0 < charge u F v q (V i q)) :
    Lock u F (V i) q := by
  have h := c.family.rows i
  refine ⟨h.1,h.2.1,c.family.base i,?_,fun _ d t ↦
    c.price.pin (c.eq i) (c.family.base i) t d a⟩
  exact le_antisymm (le_of_not_gt fun f ↦ by rw [charge_high f] at a; exact lt_irrefl _ a)
    (c.family.base i q)

theorem Table.board (c : Table u P F V v) : ∃ a, Board u P F V a := by
  choose f h using fun i ↦ positive_entry (c.eq i)
  exact ⟨f,c.family.live,fun i ↦ c.lock (h i),fun i ↦ (c.family.rows i).2.2.2.1,
    fun i ↦ (c.family.rows i).2.2.2.2,c.family.hit⟩

variable [Finite G]

theorem Price.full (c : Price u F v) (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (b : Meets u F X) (s : mass u F v X ≤ 1) : Free X = ∅ := by
  have r := le_antisymm s (c.bound _ x b)
  obtain ⟨q,d⟩ := positive_entry r
  by_contra! f
  obtain ⟨Y,y,g,h,_⟩ := boost x hu {q} (by
    rw [ncard_singleton]
    exact (ncard_pos (by toFinite_tac)).mpr f)
  exact ((b q).trans_lt (h q rfl)).not_ge (c.pin r b (fun i ↦ Or.inl (g i)) y d)

theorem Price.strict (c : Price u F v) (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (b : Meets u F X) (s : (Free X).Nonempty) : 1 < mass u F v X :=
  lt_of_not_ge fun g ↦ s.ne_empty (c.full hu x b g)

end FairMany.Tariff
