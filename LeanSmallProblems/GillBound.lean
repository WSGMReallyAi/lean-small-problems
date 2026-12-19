module

public import LeanSmallProblems.GillGap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Count

/-!
# Fixed positive gaps require unboundedly many states

A pumping bound for two runs of different letters. Compare pairs of
quantized vectors of acceptance probabilities, one coordinate per starting
state. A collision lets us transfer letters from one run to the other.
-/

@[expose] public section
noncomputable section
namespace Gill
variable {A : Type} {n m q : ℕ}

namespace PFA
variable (M : PFA A n)

/-- Acceptance of the suffix w as a function of the current state. -/
def back : List A → Fin n → ℝ
  | [] => M.accept
  | a :: w => fun i => ∑ j, M.P a i j * back w j

theorem run_eq (w : List A) (p : Fin n → ℝ) :
    M.run w p = ∑ i, p i * M.back w i := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [run, ih]
    simp only [step, back, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

theorem back_unit (w : List A) (i : Fin n) : 0 ≤ M.back w i ∧ M.back w i ≤ 1 := by
  induction w generalizing i with
  | nil => rw [back]; rcases M.binary i with h | h <;> simp [h]
  | cons a w ih =>
    rw [back]
    exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (M.pos a i j) (ih j).1,
      (Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (M.pos a i j) (ih j).2).trans_eq (M.row a i)⟩

private theorem weighted {p x y : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h : ∀ i, (q : ℝ) * x i ≤ q * y i + 1) :
    (q : ℝ) * (∑ i, p i * x i) ≤ q * (∑ i, p i * y i) + 1 := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i))
  simp only [mul_add, mul_one, Finset.sum_add_distrib, ht] at hh
  simpa only [Finset.mul_sum, mul_left_comm (q : ℝ)] using hh

/-- Store each coordinate rounded down, with an extra bin for the endpoint 1. -/
def code (q : ℕ) (w : List A) (i : Fin n) : Fin (q + 1) :=
  ⟨⌊(q : ℝ) * M.back w i⌋₊, by
    have le := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q) (M.back_unit w i).2
    exact Nat.lt_succ_of_le (by simpa using Nat.floor_mono le)⟩

theorem close {v w : List A} (h : M.code q v = M.code q w) (u : List A) :
    (q : ℝ) * M.score (u ++ v) ≤ q * M.score (u ++ w) + 1 := by
  have point (i : Fin n) : (q : ℝ) * M.back v i ≤ q * M.back w i + 1 := by
    have he : ⌊(q : ℝ) * M.back v i⌋₊ = ⌊(q : ℝ) * M.back w i⌋₊ :=
      congrArg Fin.val (congrFun h i)
    have hl := Nat.lt_floor_add_one ((q : ℝ) * M.back v i)
    rw [he] at hl
    exact hl.le.trans (add_le_add_left (Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg q) (M.back_unit w i).1)) 1)
  unfold score
  rw [run_eq, run_eq]
  apply weighted M.nonneg M.total
  induction u with
  | nil => exact point
  | cons d u ih =>
    intro i
    simp only [List.cons_append, back]
    exact weighted (M.pos d i) (M.row d i) ih

end PFA

variable {a b : A} {δ : ℝ}
open List

/-- The original two runs may be separated and surrounded by arbitrary words. -/
theorem pumping (ab : a ≠ b) (hq : 2 ≤ (q : ℝ) * δ) (u t v : List A)
    (h : Can n (u ++ replicate m a ++ t ++ replicate m b ++ v) δ) :
    m + 1 ≤ (q + 1) ^ (2 * n) := by
  classical
  obtain ⟨M, win⟩ := h
  let F (i : ℕ) := replicate i a ++ t ++ replicate m b ++ v
  let G (i : ℕ) := replicate i b ++ v
  let key (i : Fin (m + 1)) := (M.code q (F i), M.code q (G i))
  have inj : Function.Injective key := by
    intro i j he
    by_contra neq
    have fi : m - i.val + i.val = m := Nat.sub_add_cancel (by omega)
    have fj : m - j.val + j.val = m := Nat.sub_add_cancel (by omega)
    let U := u ++ replicate (m - i.val) a
    let V := U ++ replicate j.val a ++ t ++ replicate (m - j.val) b
    have first : U ++ F i = u ++ replicate m a ++ t ++ replicate m b ++ v := by
      have h1 := replicate_add (m - i.val) i.val a
      rw [fi] at h1
      simp only [U, F, append_assoc, h1]
    have middle : V ++ G j = U ++ F j := by
      have h1 := replicate_add (m - j.val) j.val b
      rw [fj] at h1
      simp only [V, G, F, append_assoc, h1]
    have len : (V ++ G i).length =
        (u ++ replicate m a ++ t ++ replicate m b ++ v).length := by
      simp only [V, G, U, length_append, length_replicate]
      omega
    have other : V ++ G i ≠ u ++ replicate m a ++ t ++ replicate m b ++ v := by
      intro bad
      have cnt := congrArg (count a) bad
      simp [V, G, U, count_replicate, ab.symm] at cnt
      omega
    have h₁ := M.close (v := F i) (w := F j) (q := q) (congrArg Prod.fst he) U
    have h₂ := M.close (v := G j) (w := G i) (q := q) (congrArg Prod.snd he.symm) V
    rw [first] at h₁
    rw [middle] at h₂
    have qp : (0 : ℝ) < q := by
      by_contra! hn
      have : (q : ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
      rw [this, zero_mul] at hq
      norm_num at hq
    linarith only [h₁, h₂, hq, mul_lt_mul_of_pos_left (win _ len other) qp]
  have hcard := Fintype.card_le_of_injective key inj
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, two_mul, pow_add] using hcard

/-- Gill's fixed-gap question. A single explicit word defeats every machine up to size k. -/
theorem unbounded (ab : a ≠ b) (hd : 0 < δ) (k : ℕ) :
    ∃ m : ℕ, ∀ n ≤ k, ¬Can n (replicate m a ++ replicate m b) δ := by
  obtain ⟨q, hq⟩ := exists_nat_ge (2 / δ)
  have hq' := (div_le_iff₀ hd).mp hq
  refine ⟨(q + 1) ^ (2 * k), fun n hn h => ?_⟩
  have hb := pumping (m := (q + 1) ^ (2 * k)) (n := n) ab hq' [] [] [] (by simpa using h)
  exact (Nat.not_succ_le_self _) (hb.trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Unboundedness stated directly for the minimum, with finite witnesses. -/
theorem exact_unbounded (ab : a ≠ b) (hd : 0 < δ) (hu : δ < 1) (k : ℕ) :
    ∃ m n : ℕ, k < n ∧ Exact n (replicate m a ++ replicate m b) δ := by
  obtain ⟨m, hm⟩ := unbounded ab hd k
  obtain ⟨n, hn⟩ := exact_exists (replicate m a ++ replicate m b) hu
  exact ⟨m, n, lt_of_not_ge (fun h => hm n h hn.1), hn⟩

end Gill
