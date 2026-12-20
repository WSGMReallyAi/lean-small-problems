module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs

/-! # Separating multisets with slots of different costs

Each slot has its own finite menu of evaluations. Zero total weight is
available by adjoining the zero matrix. A slot not used by any component
then kills the whole assignment.
-/

@[expose] public section
namespace HomSlots
open Finset
variable {I A U E K : Type*} [Fintype I] [DecidableEq I] [Fintype U]
  [Field K]

/-- Factor a product over components into independent choices for the slots. -/
theorem factor (a : I → U → K) (y : I → U → A → K) (v : I → A) (g : I → I) :
    ∑ t : I → U, (∏ j, a j (t j)) * ∏ i, y (g i) (t (g i)) (v i) =
      ∏ j, ∑ u, a j u * ∏ i with g i = j, y j u (v i) := by
  rw [Fintype.prod_sum (κ := fun _ => U)]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [← univ.prod_fiberwise g (fun i => y (g i) (t (g i)) (v i))]
  exact prod_congr rfl fun j _ => prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem unused (a : I → U → K) (y : I → U → A → K) (zero : ∀ j, ∑ u, a j u = 0)
    (v : I → A) (g : I → I) (miss : ¬Function.Surjective g) :
    (∏ j, ∑ u, a j u * ∏ i with g i = j, y j u (v i)) = 0 := by
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨j,hj⟩ := miss
  apply Finset.prod_eq_zero (mem_univ j)
  have h : (univ.filter fun i => g i = j) = ∅ := by ext; simp [hj]
  simp [h,zero]

theorem filled [DecidableEq A] (a : I → U → K) (y : I → U → A → K) (w : I → A)
    (pick : ∀ j x, ∑ u, a j u * y j u x = if x = w j then 1 else 0)
    (v : I → A) (g : I → I) (onto : Function.Surjective g) :
    (∏ j, ∑ u, a j u * ∏ i with g i = j, y j u (v i)) =
      if ∀ i, v i = w (g i) then 1 else 0 := by
  have bij := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨onto,rfl⟩
  rw [← (Equiv.ofBijective g bij).prod_comp]
  have eq : (∏ i, if v i = w (g i) then (1 : K) else 0) =
      if ∀ i, v i = w (g i) then 1 else 0 := by rw [Fintype.prod_ite_zero]; simp
  rw [← eq]
  refine prod_congr rfl fun i _ => ?_
  change (∑ u, a (g i) u * ∏ j with g j = g i, y (g i) u (v j)) = _
  have h : (univ.filter fun j => g j = g i) = {i} := by ext; simp [bij.1.eq_iff]
  simp only [h,prod_singleton,pick]

/-- Count bijections, including permutations of repeated component types. -/
noncomputable def matchSet (w v : I → A) : Finset (I → I) := by
  classical
  exact univ.filter fun g => Function.Surjective g ∧ ∀ i, v i = w (g i)

theorem self_pos (w : I → A) : 0 < (matchSet w w).card := by
  classical
  exact card_pos.mpr ⟨id, by simp [matchSet,Function.surjective_id]⟩

theorem count [DecidableEq A] (a : I → U → K) (y : I → U → A → K) (w : I → A)
    (zero : ∀ j, ∑ u, a j u = 0)
    (pick : ∀ j x, ∑ u, a j u * y j u x = if x = w j then 1 else 0)
    (v : I → A) :
    (∑ t : I → U, (∏ j, a j (t j)) * ∏ i, ∑ j, y j (t j) (v i)) =
      ((matchSet w v).card : K) := by
  classical
  simp_rw [Fintype.prod_sum (κ := fun _ => I), Finset.mul_sum]
  rw [sum_comm]
  unfold matchSet
  rw [← Finset.sum_boole]
  refine sum_congr rfl fun g _ => ?_
  rw [factor a y v g]
  by_cases h : Function.Surjective g
  · rw [filled a y w pick v g h]; simp [h]
  · rw [unused a y zero v g h]; simp [h]

/-- A single target tuple in a fixed small-word group. Competitors have
arbitrary weights and may agree with the target in all but one slot. -/
theorem witness [DecidableEq A] [CharZero K]
    (a : I → U → K) (y : I → U → A → K) (w : I → A)
    (zero : ∀ j, ∑ u, a j u = 0)
    (pick : ∀ j x, ∑ u, a j u * y j u x = if x = w j then 1 else 0)
    (s : Finset E) (c : E → K) (v : E → I → A)
    (e : E) (he : e ∈ s) (ce : c e ≠ 0) (ve : v e = w)
    (other : ∀ j ∈ s, j ≠ e → matchSet w (v j) = ∅) :
    ∃ t : I → U, ∑ j ∈ s, c j * ∏ i, ∑ r, y r (t r) (v j i) ≠ 0 := by
  have pos : ∑ j ∈ s, c j * ((matchSet w (v j)).card : K) ≠ 0 := by
    rw [sum_eq_single_of_mem e he, ve]
    · exact mul_ne_zero ce (Nat.cast_ne_zero.mpr (self_pos w).ne')
    · intro j hj ne
      simp [other j hj ne]
  by_contra! van
  apply pos
  simp_rw [← count a y w zero pick, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  have z := congrArg (fun x => (∏ i, a i (t i)) * x) (van t)
  simp only [Finset.mul_sum, mul_zero] at z
  simp_rw [mul_left_comm (c _) (∏ i, a i (t i))]
  exact z

end HomSlots
