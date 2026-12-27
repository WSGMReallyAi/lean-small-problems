module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Counting representatives in colour coordinates

For a set of independent graph vertices, the rank of the union of their
stars in the quotient by the cuts is the sum of (degree - 1) minus the
excess component count. We assume that identity and prove the grouping
criterion by an integral submodular allocation argument.
-/

@[expose] public section
namespace HomStarPacking
open Finset

variable {I : Type*} {p : ℕ}

def request (p d : ℕ) := p * (d - 2) + 1

theorem total (Y : Finset I) (d : I → ℕ) (h : ∀ i ∈ Y, 2 ≤ d i) :
    (∑ i ∈ Y, (d i - 1)) = (∑ i ∈ Y, (d i - 2)) + Y.card := by
  calc
    _ = ∑ i ∈ Y, ((d i - 2) + 1) := by
      exact sum_congr rfl fun i hi => by have := h i hi; omega
    _ = _ := by simp [sum_add_distrib]

/-- Hall's inequality for the full requests on a set of stars. -/
theorem hall (Y : Finset I) (d : I → ℕ) (h : ∀ i ∈ Y, 2 ≤ d i)
    {c rank : ℕ} (hp : 1 ≤ p) (formula : rank + c = (∑ i ∈ Y, (d i - 1)) + 1)
    (bound : p * (c - 1) ≤ (p - 1) * Y.card) :
    ∑ i ∈ Y, request p (d i) ≤ p * rank := by
  have hr := congrArg (fun n => p * n) formula
  simp only [total Y d h, Nat.mul_add, Nat.mul_one] at hr
  have hc := Nat.mul_le_mul_left p (show c ≤ c - 1 + 1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at hc
  rw [Nat.sub_mul, one_mul] at bound
  have m := Nat.mul_le_mul_right Y.card hp
  rw [one_mul] at m
  simp [request, sum_add_distrib, ← mul_sum]
  omega

/-- Partial requests may use fewer copies of each star. -/
theorem partial_hall (Y : Finset I) (d need : I → ℕ)
    (h : ∀ i ∈ Y, 2 ≤ d i) {c rank : ℕ} (hp : 1 ≤ p)
    (formula : rank + c = (∑ i ∈ Y, (d i - 1)) + 1)
    (bound : p * (c - 1) ≤ (p - 1) * Y.card)
    (small : ∀ i ∈ Y, need i ≤ request p (d i)) :
    ∑ i ∈ Y, need i ≤ p * rank :=
  (sum_le_sum small).trans (hall Y d h hp formula bound)

theorem full {d : ℕ} (n : Fin p → ℕ) (h : request p d ≤ ∑ j, n j) :
    ∃ j, d - 1 ≤ n j := by
  by_contra! small
  have he : (∑ j, n j) ≤ ∑ _j : Fin p, (d - 2) :=
    sum_le_sum fun j _ => by have := small j; omega
  simp at he
  unfold request at h
  omega

/-- All subsets of a colour class leave a connected graph. -/
theorem grouping (d : I → ℕ) (c rank : Finset I → ℕ)
    (n : I → Fin p → ℕ)
    (positive : ∀ Y, 1 ≤ c Y)
    (formula : ∀ Y, rank Y + c Y = (∑ i ∈ Y, (d i - 1)) + 1)
    (enough : ∀ i, request p (d i) ≤ ∑ j, n i j)
    (cap : ∀ Y j, (∑ i ∈ Y, n i j) ≤ rank Y) :
    ∃ f : I → Fin p, ∀ Y j, (∀ i ∈ Y, f i = j) → c Y = 1 := by
  choose f hf using fun i => full (n i) (enough i)
  refine ⟨f, fun Y j mono => ?_⟩
  have lower : (∑ i ∈ Y, (d i - 1)) ≤ rank Y := by
    refine le_trans (sum_le_sum ?_) (cap Y j)
    intro i hi
    rw [← mono i hi]
    exact hf i
  have := positive Y
  have := formula Y
  omega

/-- Passing from the sum of boundaries of deletion components to the
input inequality with p = d + 1. -/
theorem boundary {c m d : ℕ}
    (cuts : 1 < c → (d + 1) * c ≤ d * m) :
    (d + 1) * (c - 1) ≤ (d + 1 - 1) * m := by
  by_cases h : 1 < c
  · simpa using (Nat.mul_le_mul_left (d + 1) (Nat.sub_le c 1)).trans (cuts h)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]


section Allocation
variable [DecidableEq I]

structure Rank (r : Finset I → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  sub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

def takeOne (x : I) (r : Finset I → ℕ) (Y : Finset I) :=
  min (r Y) (r (insert x Y) - 1)

theorem residual {r : Finset I → ℕ} (h : Rank r) (x : I)
    (pos : 0 < r {x}) : Rank (takeOne x r) := by
  have positive (A : Finset I) : 0 < r (insert x A) :=
    pos.trans_le (h.mono (singleton_subset_iff.mpr (mem_insert_self _ _)))
  constructor
  · simp [takeOne,h.empty]
  · intro A B sub
    exact min_le_min (h.mono sub) (Nat.sub_le_sub_right (h.mono (insert_subset_insert x sub)) _)
  · intro A B
    have mixed (U V : Finset I) : r (insert x (U ∪ V)) + r (U ∩ V) ≤
        r (insert x U) + r V := by
      rw [← insert_union]
      apply le_trans _ (h.sub (insert x U) V)
      exact Nat.add_le_add_left (h.mono (inter_subset_inter (subset_insert _ _) (Subset.refl _))) _
    have m := mixed A B
    have n := mixed B A
    rw [union_comm B A,inter_comm B A] at n
    have j := h.sub (insert x A) (insert x B)
    rw [← insert_union_distrib,← insert_inter_distrib] at j
    have q := h.sub A B
    have := positive (A ∪ B)
    have := positive (A ∩ B)
    unfold takeOne
    omega

variable [Finite I]

def Room (r : Fin p → Finset I → ℕ) (need : I → ℕ) :=
  ∀ Y : Finset I, (∑ i ∈ Y, need i) ≤ ∑ j, r j Y

/-- The union of the tight sets avoiding x has a colour with spare capacity. -/
theorem available (r : Fin p → Finset I → ℕ) (h : ∀ j, Rank (r j))
    (need : I → ℕ) (room : Room r need) (x : I) (pos : 0 < need x) :
    ∃ j, ∀ Y : Finset I, x ∉ Y →
      (∑ i ∈ Y, need i) = ∑ a, r a Y → r j Y < r j (insert x Y) := by
  let := Fintype.ofFinite I
  let tight (Y : Finset I) := x ∉ Y ∧ (∑ i ∈ Y, need i) = ∑ a, r a Y
  have empty : tight ∅ := by
    simp [tight, fun j => (h j).empty]
  obtain ⟨S,hS,large⟩ := exists_max_image (univ.filter tight) card
    ⟨_, mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨xs,eq⟩ := (mem_filter.mp hS).2
  have extra := room (insert x S)
  rw [sum_insert xs,eq] at extra
  obtain ⟨j,-,inc⟩ := exists_lt_of_sum_lt ((Nat.lt_add_of_pos_left pos).trans_le extra)
  refine ⟨j,fun Y xy ey => ?_⟩
  have e : (∑ i ∈ S ∪ Y, need i) = ∑ a, r a (S ∪ Y) := by
    have q := sum_le_sum (s := univ) (fun a _ => (h a).sub S Y)
    rw [sum_add_distrib,sum_add_distrib,← eq,← ey,← sum_union_inter] at q
    exact le_antisymm (room _) (Nat.le_of_add_le_add_right
      ((Nat.add_le_add_left (room (S ∩ Y)) _).trans q))
  have sub : Y ⊆ S := by
    have big := large (S ∪ Y) (mem_filter.mpr ⟨mem_univ _,by exact ⟨by simp [xs,xy],e⟩⟩)
    exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left big).symm
  have l := (h j).sub S (insert x Y)
  rw [union_insert, union_eq_left.mpr sub,inter_insert_of_notMem xs,inter_eq_right.mpr sub] at l
  omega

/-- Integral distribution among colours without invoking Rado's theorem.
Reserving a single unit reduces each affected rank by at most one. -/
theorem allocate (r : Fin p → Finset I → ℕ) (h : ∀ j, Rank (r j))
    (need : I → ℕ) (room : Room r need) :
    ∃ n : I → Fin p → ℕ, (∀ i, need i = ∑ j, n i j) ∧
      ∀ Y j, (∑ i ∈ Y, n i j) ≤ r j Y := by
  let := Fintype.ofFinite I
  by_cases zero : ∀ i, need i = 0
  · exact ⟨fun _ _ => 0, by simp [zero]⟩
  obtain ⟨x,nz⟩ := not_forall.mp zero
  have pos := Nat.pos_of_ne_zero nz
  obtain ⟨j,ok⟩ := available r h need room x pos
  have step : 0 < r j {x} := by
    have e : (∑ i ∈ (∅ : Finset I), need i) = ∑ a, r a ∅ := by
      simp [fun a => (h a).empty]
    simpa [(h j).empty] using ok ∅ (notMem_empty _) e
  let m (i : I) := if x = i then need i - 1 else need i
  let s (a : Fin p) := if j = a then takeOne x (r a) else r a
  have hs (a : Fin p) : Rank (s a) := by
    by_cases eq : j = a
    · subst a
      simpa [s] using residual (h j) x step
    · simpa [s,eq] using h a
  have msum (Y : Finset I) : (∑ i ∈ Y, m i) + (if x ∈ Y then 1 else 0) =
      ∑ i ∈ Y, need i := by
    have t := sum_ite_eq Y x (fun _ => (1 : ℕ))
    rw [← t, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : x = i
    · subst i; simp [m,Nat.sub_add_cancel pos]
    · simp [e,m]
  have small : Room s m := by
    intro Y
    have u := room Y
    have v := msum Y
    have le := (h j).mono (subset_insert x Y)
    have g : (∑ a, s a Y) + r j Y = (∑ a, r a Y) + takeOne x (r j) Y := by
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun a => r a Y) (mem_univ j)]
      have e : (∑ a ∈ univ.erase j, s a Y) = ∑ a ∈ univ.erase j, r a Y := by
        exact sum_congr rfl fun a ha => by simp [s,(mem_erase.mp ha).1.symm]
      rw [e]
      simp [s,add_comm,add_left_comm]
    by_cases xy : x ∈ Y
    · rw [ite_eq_left xy] at v; unfold takeOne at g; omega
    by_cases tight : (∑ i ∈ Y, need i) = ∑ a, r a Y
    · have := ok Y xy tight
      unfold takeOne at g; omega
    · unfold takeOne at g; omega
  have dec : (∑ i, m i) < ∑ i, need i := by
    have := msum univ
    simp only [mem_univ, ↓reduceIte] at this
    omega
  obtain ⟨n,hn,cap⟩ := allocate s hs m small
  refine ⟨fun i a => n i a + if x = i then (if j = a then 1 else 0) else 0,?_,?_⟩
  · intro i
    rw [sum_add_distrib,← hn]
    by_cases e : x = i
    · subst i
      simp [m, Nat.sub_add_cancel pos]
    · simp [m,e]
  · intro Y a
    have e := cap Y a
    rw [sum_add_distrib,sum_ite_eq]
    by_cases ja : j = a
    · subst a
      simp only [s, ↓reduceIte, takeOne] at e
      simp only [↓reduceIte]
      by_cases xy : x ∈ Y
      · have one : 0 < r j Y := step.trans_le ((h j).mono (singleton_subset_iff.mpr xy))
        rw [insert_eq_of_mem xy] at e
        rw [ite_eq_left xy]; omega
      · simp [xy]; omega
    · simpa [s,ja] using e
termination_by letI := Fintype.ofFinite I
               ∑ i, need i
decreasing_by exact dec

/-- Construct the colouring directly from the submodular star-rank data
and the component inequality, without presupposing representatives. -/
theorem partition (d : I → ℕ) (c rank : Finset I → ℕ) (hp : 1 ≤ p)
    (two : ∀ i, 2 ≤ d i)
    (positive : ∀ Y, 1 ≤ c Y)
    (formula : ∀ Y, rank Y + c Y = (∑ i ∈ Y, (d i - 1)) + 1)
    (hr : Rank rank)
    (bound : ∀ Y, p * (c Y - 1) ≤ (p - 1) * Y.card) :
    ∃ f : I → Fin p, ∀ Y j, (∀ i ∈ Y, f i = j) → c Y = 1 := by
  have room : Room (fun _ : Fin p => rank) (fun i => request p (d i)) := by
    intro Y
    simpa using hall Y d (fun i _ => two i) hp (formula Y) (bound Y)
  obtain ⟨n,h,cap⟩ := allocate _ (fun _ => hr) _ room
  exact grouping d c rank n positive formula (fun i => (h i).le) cap


open Module
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [Finite I] in
/-- Star spans induce a normalized, monotone, submodular rank. -/
theorem span_rank (E : I → Submodule K W) :
    Rank (fun Y : Finset I => finrank K ↥(Y.sup E)) := by
  constructor
  · simp
  · intro A B sub
    exact Submodule.finrank_mono (Finset.sup_mono sub)
  · intro A B
    rw [Finset.sup_union, ← Submodule.finrank_sup_add_finrank_inf_eq (A.sup E) (B.sup E)]
    apply Nat.add_le_add_left
    apply Submodule.finrank_mono
    exact le_inf (Finset.sup_mono inter_subset_left) (Finset.sup_mono inter_subset_right)

omit [DecidableEq I] in
/-- Only the dimensions in the cut quotient and the deletion component
inequality have to be supplied by the graph. -/
theorem stars (E : I → Submodule K W) (d : I → ℕ) (c : Finset I → ℕ) (hp : 1 ≤ p)
    (two : ∀ i, 2 ≤ d i) (positive : ∀ Y, 1 ≤ c Y)
    (formula : ∀ Y : Finset I, finrank K ↥(Y.sup E) + c Y = (∑ i ∈ Y, (d i - 1)) + 1)
    (bound : ∀ Y, p * (c Y - 1) ≤ (p - 1) * Y.card) :
    ∃ f : I → Fin p, ∀ Y j, (∀ i ∈ Y, f i = j) → c Y = 1 := by
  classical
  exact partition d c _ hp two positive formula (span_rank E) bound

omit [DecidableEq I] in
/-- In the uniform case, enough edges on the boundary of each surviving
component yield a partition into at most d+1 classes. -/
theorem uniform (E : I → Submodule K W) (d : ℕ) (two : 2 ≤ d)
    (c : Finset I → ℕ) (positive : ∀ Y, 1 ≤ c Y)
    (formula : ∀ Y : Finset I, finrank K ↥(Y.sup E) + c Y = Y.card * (d - 1) + 1)
    (cuts : ∀ Y, 1 < c Y → (d + 1) * c Y ≤ d * Y.card) :
    ∃ f : I → Fin (d + 1), ∀ Y j, (∀ i ∈ Y, f i = j) → c Y = 1 := by
  exact stars E (fun _ => d) c (Nat.succ_pos _) (fun _ => two) positive
    (fun Y => by simpa using formula Y) (fun Y => boundary (cuts Y))

end Allocation
end HomStarPacking
