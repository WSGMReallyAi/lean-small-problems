module
public import LeanSmallProblems.HomPolynomials.Names
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! # Local certificates for the nearest marked vertices

The only marked vertices are sources chosen inside the ordinary graph.
A tie is resolved by the least source colour. Each positive level needs
two products of local indicators, regardless of the degree.
-/
@[expose] public section
namespace HomBeacon
open Finset
variable {V : Type*}

structure Report (G : V → V → Prop) (s : V → Prop) (c : V → ℕ) where
  h : V → ℕ
  key : V → ℕ
  init : ∀ i, h i = 0 ↔ s i
  start : ∀ i, s i → key i = c i
  slope : ∀ i j, G i j → h i ≤ h j + 1
  step : ∀ i, h i ≠ 0 → ∃ j, G i j ∧ h i = h j + 1 ∧ key i = key j
  tie : ∀ i j, G i j → h i = h j + 1 → key i ≤ key j

variable {G : V → V → Prop} {s : V → Prop} {c : V → ℕ}

theorem level_le (x y : Report G s c) (i : V) : x.h i ≤ y.h i := by
  by_cases zero : y.h i = 0
  · rw [(x.init i).mpr ((y.init i).mp zero)]
    exact Nat.zero_le _
  obtain ⟨j,e,down,_⟩ := y.step i zero
  rw [down]
  exact (x.slope i j e).trans (Nat.add_le_add_right (level_le x y j) 1)
termination_by y.h i
decreasing_by omega

theorem level_eq (x y : Report G s c) (i : V) : x.h i = y.h i :=
  le_antisymm (level_le x y i) (level_le y x i)

theorem key_le (x y : Report G s c) (i : V) : x.key i ≤ y.key i := by
  by_cases zero : y.h i = 0
  · have seed := (y.init i).mp zero
    rw [x.start i seed, y.start i seed]
  obtain ⟨j,e,down,eq⟩ := y.step i zero
  rw [eq]
  have prev : x.h i = x.h j + 1 := by rw [level_eq x y i,level_eq x y j,down]
  exact (x.tie i j e prev).trans (key_le x y j)
termination_by y.h i
decreasing_by omega

theorem unique (x y : Report G s c) : x = y := by
  have hl : x.h = y.h := funext (level_eq x y)
  have hk : x.key = y.key := funext fun i => le_antisymm (key_le x y i) (key_le y x i)
  cases x
  cases y
  congr

/-- Local choice of satisfying or violating the predecessor condition. -/
theorem gate {E R : Type*} [Fintype E] [CommRing R]
    (ok prev : E → Prop) [DecidablePred ok] [DecidablePred prev] :
    (∏ e, if ok e then (1 : R) else 0) -
      (∏ e, if ok e ∧ ¬prev e then (1 : R) else 0) =
      if (∀ e, ok e) ∧ (∃ e, prev e) then 1 else 0 := by
  classical
  by_cases h : ∀ e, ok e
  · by_cases b : ∃ e, prev e
    · obtain ⟨i,hi⟩ := b
      have no : (∏ e, if ok e ∧ ¬prev e then (1 : R) else 0) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [hi])
      rw [no]
      simp [h,show ∃ e, prev e from ⟨i,hi⟩]
    · push Not at b
      simp [h,b]
  · have hn := h
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),prod_eq_zero (mem_univ i) (by simp [hi])]
    simp [h]

section Role

variable {E A X K : Type*} [Fintype E] [Fintype V] [DecidableEq V]
  [Fintype A] [Fintype X] [CommSemiring K]

/-- Endpoints are ordered only to state the formula. Symmetric edge weights
give the usual undirected partition function. -/
def value (l r : E → V) (W : A → A → K) (w : A → K) :=
  ∑ f : V → A, (∏ i, w (f i)) * ∏ e, W (f (l e)) (f (r e))

def inc (l r : E → V) (P : A → X → A → K) (f : V → A) (v : V) (x : X) :=
  (∏ e with l e = v, P (f v) x (f (r e))) * ∏ e with r e = v, P (f v) x (f (l e))

def pair (P : A → X → A → K) (i j : A × X) :=
  P i.1 i.2 j.1 * P j.1 j.2 i.1

theorem localize (l r : E → V) (P : A → X → A → K) (w : A → X → K) :
    value l r (pair P) (fun i => w i.1 i.2) =
    ∑ f : V → A, ∏ v, ∑ x, w (f v) x * inc l r P f v x := by
  unfold value
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow V (fun _ => A) (fun _ => X)).symm]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : V => X)]
  refine sum_congr rfl fun g _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply,pair,inc,prod_mul_distrib]
  congr 1
  congr 1
  · rw [← univ.prod_fiberwise l (fun e => P (f (l e)) (g (l e)) (f (r e)))]
    refine prod_congr rfl fun v _ => prod_congr rfl fun e he => ?_
    rw [(mem_filter.mp he).2]
  · rw [← univ.prod_fiberwise r (fun e => P (f (r e)) (g (r e)) (f (l e)))]
    refine prod_congr rfl fun v _ => prod_congr rfl fun e he => ?_
    rw [(mem_filter.mp he).2]

end Role
end HomBeacon
