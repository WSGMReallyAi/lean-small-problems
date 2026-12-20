module
public import LeanSmallProblems.HomPolynomials.PowerChart
public import LeanSmallProblems.HomPolynomials.Anchors
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-! # Regular padding, common margins and the limits of anchor names
The entries are multiplicities. The construction includes zero padding before
centring, never isolated vertices in the output. -/

@[expose] public section
namespace HomCenter
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def row (A : I → J → ℤ) (i : I) := ∑ j, A i j
def col (A : I → J → ℤ) (j : J) := ∑ i, A i j
def total (A : I → J → ℤ) := ∑ i, row A i

def centered (m b : ℤ) (A : I → J → ℤ) (i : I) (j : J) :=
  b + m * A i j - row A i - col A j

theorem regular_left (m b : ℤ) (A : I → J → ℤ) (h : (Fintype.card J : ℤ) = m) (i : I) :
    row (centered m b A) i = m * b - total A := by
  unfold row centered total col row
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,h]
  rw [sum_comm (f := fun j i => A i j)]
  ring

theorem regular_right (m b : ℤ) (A : I → J → ℤ) (h : (Fintype.card I : ℤ) = m) (j : J) :
    col (centered m b A) j = m * b - total A := by
  unfold col centered total row col
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,h]
  ring

theorem positive {m b : ℤ} (A : I → J → ℤ) (i : I) (j : J)
    (hb : row A i + col A j < b) (hm : 0 ≤ m) (ha : 0 ≤ A i j) :
    0 < centered m b A i j := by
  unfold centered
  have := mul_nonneg hm ha
  omega

def rect (A : I → J → ℤ) (s : Finset I) (t : Finset J) :=
  ∑ i ∈ s, ∑ j ∈ t, A i j

theorem aggregate (m b : ℤ) (A : I → J → ℤ) (s : Finset I) (t : Finset J) :
    rect (centered m b A) s t =
      s.card * (t.card : ℤ) * b + m * rect A s t -
      t.card * (∑ i ∈ s, row A i) - s.card * (∑ j ∈ t, col A j) := by
  unfold rect centered
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

/-- If a designated entry has background weight, both its endpoints are blank. -/
theorem blank {m b : ℤ} (A : I → J → ℤ) (i : I) (j : J)
    (hi : 0 ≤ row A i) (hj : 0 ≤ col A j) (small : row A i + col A j < m)
    (e : centered m b A i j = b) : row A i = 0 ∧ col A j = 0 := by
  unfold centered at e
  by_cases h : 0 < A i j
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ A i j by omega) (show 0 ≤ m by omega)
    omega
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (le_of_not_gt h)
  omega

/-- Rectangular scores undo centring without any degree interpolation. -/
theorem decode (m b : ℤ) (A : I → J → ℤ) (s : Finset I) (t : Finset J)
    (x : I) (y : J) (hx : row A x = 0) (hy : col A y = 0)
    (zx : ∀ j, A x j = 0) (zy : ∀ i, A i y = 0) :
    m * rect A s t = rect (centered m b A) s t -
      t.card * rect (centered m b A) s {y} -
      s.card * rect (centered m b A) {x} t + s.card * (t.card : ℤ) * b := by
  rw [aggregate,aggregate,aggregate]
  simp only [rect,hx,hy,zx,zy,sum_singleton,card_singleton,sum_const_zero, Nat.cast_one]
  ring

theorem digit {m a a' u u' : ℤ} (lo : 0 ≤ u) (hi : u < m)
    (lo' : 0 ≤ u') (hi' : u' < m)
    (eq : m * a - u = m * a' - u') : a = a' ∧ u = u' := by
  have le {i j x y : ℤ} (l : 0 ≤ x) (h : y < m)
      (e : m * i - x = m * j - y) : j ≤ i := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) (show 0 ≤ m by omega)
    rw [mul_add,mul_one] at this
    omega
  have h := le lo hi' eq
  have h' := le lo' hi eq.symm
  have he : a = a' := by omega
  subst a'
  exact ⟨rfl, by omega⟩

omit [Fintype I] [Fintype J] in
/-- A zero row and column remove the additive ambiguity on a pinned rectangle. -/
theorem uniqueMargins (r r' : I → ℤ) (c c' : J → ℤ)
    (nr : ∀ i, 0 ≤ r' i) (nc : ∀ j, 0 ≤ c' j)
    (x : I) (y : J) (hx : r x = 0) (hy : c y = 0)
    (same : ∀ i j, r i + c j = r' i + c' j) : r = r' ∧ c = c' := by
  have := same x y
  have := nr x
  have := nc y
  constructor
  · funext i
    have := same i y
    omega
  · funext j
    have := same x j
    omega

/-- Exceptional diagonal markers change only their own row and column. -/
def marker [DecidableEq I] (d : I → ℤ) (i j : I) := if i = j then d i else 0

theorem markedMargins [DecidableEq I] (A : I → I → ℤ) (d : I → ℤ) (i : I) :
    row (fun x y => A x y + marker d x y) i = row A i + d i ∧
    col (fun x y => A x y + marker d x y) i = col A i + d i := by
  simp [row,col,marker,sum_add_distrib]

omit [Fintype I] in
/-- One label of minimum positive mass singles out exactly one vertex. -/
theorem singleton {s : Finset I} (d : I → ℕ) (m : ℕ) (hm : 0 < m)
    (low : ∀ i ∈ s, m ≤ d i) (mass : ∑ i ∈ s, d i = m) : s.card = 1 := by
  have e := sum_le_sum low
  rw [sum_const,smul_eq_mul,mass] at e
  have l : s.card ≤ 1 := le_of_mul_le_mul_right (by simpa using e) hm
  have p : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (by intro h; simp [h] at mass; omega)
  exact le_antisymm l (card_pos.mpr p)

section Rows
variable {A : Type*} [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem renamed (x : I → A) (inj : Function.Injective x) :
    Function.Injective (fun σ : Equiv.Perm I => fun i => x (σ i)) := by
  intro σ τ h
  exact Equiv.ext fun i => inj (congrFun h i)

theorem factorial (x : I → A) (inj : Function.Injective x) [DecidableEq A] :
    (univ.image (fun σ : Equiv.Perm I => fun i => x (σ i))).card =
      (Fintype.card I).factorial := by
  rw [card_image_of_injective _ (renamed x inj), card_univ,Fintype.card_perm]

end Rows

end HomCenter
