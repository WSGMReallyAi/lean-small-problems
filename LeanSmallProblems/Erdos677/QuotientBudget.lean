module

public import LeanSmallProblems.Erdos677

/-!
# 多个节点的差商分母

长度 k 的连续积在 r 次取差商后，分母代价至多为
L(k) L(⌊k/2⌋) ... L(⌊k/r⌋)。本文件只用自然数中的阶乘和最小公倍数。
-/

@[expose] public section
namespace Erdos677.QuotientBudget
open Finset
open scoped Nat

def scale (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => scale k r * Nat.lcmUpto (k / (r + 1))

variable {k p b i j : ℕ}

theorem pos (k r : ℕ) : 0 < scale k r := by
  induction r with
  | zero => simp [scale]
  | succ r ih => exact Nat.mul_pos ih (Nat.lcmUpto_pos _)

theorem count (hp : p.Prime) (hb : Nat.log p k < b) (j : ℕ) :
    Nat.log p (k / (j + 1)) = ∑ e ∈ Ico 1 b, if j < k / p ^ e then 1 else 0 := by
  let t := Nat.log p (k / (j + 1))
  have ht : t < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self _ _)) hb
  have hs : {e ∈ Ico 1 b | j < k / p ^ e} = Ioc 0 t := by
    ext e
    rw [mem_filter,mem_Ico,mem_Ioc]
    have he : 0 < e → (j < k / p ^ e ↔ e ≤ t) := by
      intro he
      rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (pow_pos hp.pos _),mul_comm,
        ← Nat.le_div_iff_mul_le (Nat.succ_pos j)]
      unfold t
      by_cases hz : k / (j + 1) = 0
      · rw [hz,Nat.log_zero_right]
        have := pow_pos hp.pos e
        omega
      exact (Nat.le_log_iff_pow_le hp.one_lt hz).symm
    by_cases hz : 0 < e
    · rw [he hz]; omega
    omega
  rw [sum_boole,hs,Nat.card_Ioc,Nat.sub_zero,Nat.cast_id]

theorem read (hp : p.Prime) (hb : Nat.log p k < b) (r : ℕ) :
    (scale k r).factorization p = ∑ e ∈ Ico 1 b, min r (k / p ^ e) := by
  induction r with
  | zero => simp [scale]
  | succ r ih =>
    rw [scale,Nat.factorization_mul (pos _ _).ne' (Nat.lcmUpto_pos _).ne',
      Finsupp.add_apply,Nat.factorization_lcmUpto _ hp,ih,count hp hb,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split <;> omega

theorem divides (k r : ℕ) : scale k r ∣ k ! := by
  rw [← Nat.factorization_prime_le_iff_dvd (pos _ _).ne' (Nat.factorial_pos _).ne']
  intro p hp
  have hb := Nat.lt_succ_self (Nat.log p k)
  rw [read hp hb,Nat.factorization_factorial hp hb]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem carry {q : ℕ} (hq : 0 < q) (he : k = i + 1 + j) (r : ℕ) :
    k / q + min r (j / q) ≤ min (r + 1) (k / q) + i / q + j / q := by
  have ht : k / q < i / q + j / q + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have hi := Nat.mod_add_div i q
    have hj := Nat.mod_add_div j q
    have := Nat.mod_lt i hq
    have := Nat.mod_lt j hq
    rw [add_mul,add_mul,mul_comm (i / q),mul_comm (j / q)]
    omega
  exact (show ∀ u v w : ℕ, w < u + v + 2 →
    w + min r v ≤ min (r+1) w + u + v from by
      intros; simp only [min_def]; split_ifs <;> omega) _ _ _ ht

theorem split (he : k = i + 1 + j) (r : ℕ) :
    k ! * scale j r ∣ scale k (r + 1) * i ! * j ! := by
  have h₀ := pos j r
  have h₁ := pos k (r + 1)
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have hb := Nat.lt_succ_self (Nat.log p k)
  have hi := lt_of_le_of_lt (Nat.log_mono_right (by omega : i ≤ k)) hb
  have hj := lt_of_le_of_lt (Nat.log_mono_right (by omega : j ≤ k)) hb
  rw [Nat.factorization_mul (by positivity) h₀.ne',
    Nat.factorization_mul (by positivity) (Nat.factorial_pos j).ne',
    Nat.factorization_mul h₁.ne' (Nat.factorial_pos i).ne']
  simp only [Finsupp.add_apply,read hp hb,read hp hj,Nat.factorization_factorial hp hb,
    Nat.factorization_factorial hp hi,Nat.factorization_factorial hp hj,← sum_add_distrib]
  exact sum_le_sum fun _ _ => carry (pow_pos hp.pos _) he r

end Erdos677.QuotientBudget
