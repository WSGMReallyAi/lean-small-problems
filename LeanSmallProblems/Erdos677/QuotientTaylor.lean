module

public import LeanSmallProblems.Erdos677.QuotientDecision

/-!
# 预先固定系数的单行多项式

固定长度、间距、起点周期类和行号后，任意阶的所有系数不再含实际起点。
-/

@[expose] public section
namespace Erdos677.QuotientTaylor
open Finset QuotientJet QuotientRead QuotientBudget Period
open scoped Nat

def term (b : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => block b k
  | r + 1 => ∑ i ∈ range k, block b i * term (b + i + 1) (k - 1 - i) r

theorem expansion (b x : ℤ) (k r : ℕ) :
    sample (b+x) k (List.replicate r x) = ∑ j ∈ range r, term b k j * x ^ j := by
  induction r generalizing b k with
  | zero => simp [sample]
  | succ r ih =>
    rw [List.replicate_succ,sample,add_sub_cancel_right,sum_range_succ']
    have hh (i : ℕ) : b + x + i + 1 = b + i + 1 + x := by ring
    simp only [hh,ih,term,pow_zero,mul_one,mul_sum,sum_mul]
    rw [sum_comm (s := range k),add_comm]
    congr 1
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [pow_succ]; ring

def weight (k d a i j : ℕ) : ℤ :=
  coef a (a+d) k * term (-(i : ℤ)) k j - coef (a+d) a k * term (-(d : ℤ) - i) k j

def value (k d a i r x : ℕ) : ℤ :=
  ∑ j ∈ range r, weight k d a i j * (x : ℤ) ^ j

def valid (k d a i r x : ℕ) :=
  (k ! : ℤ) * (x : ℤ) ^ r ∣ scale k r * value k d a i r x

theorem quadratic (k d a i x : ℕ) :
    value k d a i 3 x = weight k d a i 0 + weight k d a i 1 * x + weight k d a i 2 * (x : ℤ)^2 := by
  simp [value,sum_range_succ]

variable {n k a d : ℕ}

theorem translate (ha : n ≡ a [MOD Nat.lcmUpto (k - 1)]) (i r : ℕ) :
    QuotientRead.read (n+d) n k (List.replicate r ((n+d+i : ℕ) : ℤ)) = value k d a i r (n+d+i) := by
  have hp : coef n (n+d) k = coef a (a+d) k ∧ coef (n+d) n k = coef (a+d) a k := by
    unfold coef
    rw [periodic ha,periodic (ha.add_right d)]
    exact ⟨rfl,rfl⟩
  let x := ((n+d+i : ℕ) : ℤ)
  have hm : ((n+d : ℕ) : ℤ) = -(i : ℤ) + x := by unfold x; omega
  have hn : (n : ℤ) = -(d : ℤ) - i + x := by unfold x; omega
  unfold QuotientRead.read
  rw [hp.1,hp.2,hm,hn,expansion,expansion,value,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold weight x; ring

theorem row_iff (ha : n ≡ a [MOD Nat.lcmUpto (k - 1)]) (i r : ℕ) :
    row (n+d) n k r (n+d+i) ↔ valid k d a i r (n+d+i) := by
  rw [row,passes,List.prod_replicate,List.length_replicate,translate ha,valid]

end Erdos677.QuotientTaylor
