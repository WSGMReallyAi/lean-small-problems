module

public import LeanSmallProblems.Erdos677.JointPrime

/-!
# 整数标号族与赋值矩阵

每列允许任意行列重叠及负指数。先将系数组合成区间上的两组整数权重。
-/

@[expose] public section
namespace Erdos677.JointRead
open Finset CutRatio CutPacking JointInitial JointPrime
variable {ι : Type*} [Fintype ι] {p m n k L : ℕ}
  {F G : ι → ℕ → ℤ} {z : ι → ℤ}

def combine (F : ι → ℕ → ℤ) (z : ι → ℤ) (i : ℕ) := ∑ j, z j * F j i

def table (m n k : ℕ) (F G : ι → ℕ → ℤ) (p : ℕ) (j : ι) :=
  valuation m n k (F j) (G j) p

def cost (k : ℕ) (F G : ι → ℕ → ℤ) := ∑ j, (mass k (F j) + mass k (G j))

theorem size (F : ι → ℕ → ℤ) (k : ℕ) (hz : ∀ j, (z j).natAbs ≤ L) :
    mass k (combine F z) ≤ L * ∑ j, mass k (F j) := by
  rw [mass]
  simp only [JointInitial.mass, Finset.mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun i _ ↦ (Int.natAbs_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (hz j)

theorem balance (hb : ∀ j, total k (F j) = total k (G j)) (z : ι → ℤ) :
    total k (combine F z) = total k (combine G z) := by
  simp only [total, combine]
  rw [sum_comm, sum_comm (f := fun i j ↦ z j * G j i)]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← total, ← total, hb]

theorem side_combine (F : ι → ℕ → ℤ) (z : ι → ℤ) (m k p : ℕ) :
    side m k (combine F z) p = ∑ j, z j * side m k (F j) p := by
  simp only [side, combine, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [sum_comm]

theorem evaluate (F G : ι → ℕ → ℤ) (z : ι → ℤ) (m n k p : ℕ) :
    valuation m n k (combine F z) (combine G z) p = JointBox.read (table m n k F G p) z := by
  simp only [valuation, side_combine, JointBox.read, table, mul_sub, sum_sub_distrib]

theorem width (hm : n ≤ m) (k : ℕ) (F G : ι → ℕ → ℤ) (p : ℕ) :
    ∑ j, (table m n k F G p j).natAbs ≤ cost k F G * Nat.log 2 (m + k) := by
  rw [cost, Finset.sum_mul]
  exact sum_le_sum fun j _ ↦ JointPrime.bound hm k (F j) (G j) p

omit [Fintype ι] in
theorem order_prod {s : Finset ι} {a : ι → ℚ} (hp : p.Prime)
    (ha : ∀ i ∈ s, 0 < a i) : padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 < a j := fun j hj ↦ ha j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValRat.mul (ha i (mem_insert_self _ _)).ne'
      (prod_pos hs).ne', ih hs]

theorem order_side (hp : p.Prime) (m k : ℕ) (f : ℕ → ℤ) :
    padicValRat p (powers m k f) = side m k f p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [powers, order_prod hp (by
    intro i hi
    have := (mem_Ioc.mp hi).1
    positivity)]
  apply sum_congr rfl
  intro i _
  rw [padicValRat.zpow, ← Nat.cast_add, padicValRat.of_nat, Nat.factorization_def _ hp]

theorem relation (he : ∏ j, ratio m n k (F j) (G j) ^ z j = 1) (p : ℕ) :
    JointBox.read (table m n k F G p) z = 0 := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have ho := congrArg (padicValRat p) he
    rw [order_prod hp (by
      intro i _
      exact zpow_pos (div_pos (pos _ _ _) (pos _ _ _)) _), padicValRat.one] at ho
    simp only [padicValRat.zpow, ratio, padicValRat.div (pos _ _ _).ne' (pos _ _ _).ne',
      order_side hp] at ho
    exact ho
  · simp [JointBox.read, table, valuation, side, Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos677.JointRead
