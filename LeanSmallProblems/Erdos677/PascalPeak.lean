module

public import LeanSmallProblems.Erdos677.BlockRatio

/-!
# 同一整数的倒数差分

用零起下标。阶数 r 对应 r + 1 项。每阶分母整除原窗口的最小公倍数；
取满窗口后，最高阶正整数商整除一个只依赖长度的整数。
-/

@[expose] public section
namespace Erdos677.PascalPeak
open Finset Period Erdos677.Alignment Erdos677.Alignment.Sieve
open scoped Nat

variable {a b r i k G : ℕ}

def den (a r : ℕ) := (r + 1) * (a + r + 1).choose (r + 1)

def top (a r : ℕ) := r ! / loss a (r + 1)

def budget (r : ℕ) := Nat.lcmUpto (r + 1) / (r + 1)

theorem pos (a r : ℕ) : 0 < den a r :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (by omega))

theorem rise (r : ℕ) : StrictMono fun a => den a r := by
  apply strictMono_nat_of_lt_succ
  intro a
  unfold den
  rw [show a + 1 + r + 1 = (a + r + 1) + 1 by omega, Nat.choose_succ_succ' (a + r + 1) r]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
    (Nat.succ_pos _)

theorem split (a r : ℕ) : den a r * top a r = lcmInterval a (r + 1) := by
  apply Nat.eq_of_mul_eq_mul_left (loss_pos a (r + 1))
  have h : loss a (r + 1) ∣ r ! := loss_dvd (Nat.succ_pos r) a
  rw [recover, prodI_eq_factorial_mul_choose, Nat.factorial_succ, ← add_assoc, top,
    mul_left_comm, Nat.mul_div_cancel' h, den]
  ring

theorem den_dvd (a r : ℕ) : den a r ∣ lcmInterval a (r + 1) := ⟨_, (split a r).symm⟩

theorem top_pos (a r : ℕ) : 0 < top a r :=
  Nat.pos_of_mul_pos_left (by rw [split]; exact lcmInterval_pos _ _)

theorem top_dvd (a r : ℕ) : top a r ∣ budget r := by
  have h : r + 1 ∣ Nat.lcmUpto (r + 1) := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval (by omega) (by omega)
  rw [budget, Nat.dvd_div_iff_mul_dvd h]
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.choose_pos (show r + 1 ≤ a + (r + 1) by omega))
  rw [mul_right_comm, ← add_assoc a, ← den, split]
  exact interval_dvd a (r + 1)

theorem base (r : ℕ) : top 0 r = budget r := by
  have h := split 0 r
  rw [den, zero_add, Nat.choose_self, mul_one, lcmInterval_zero_eq_lcmUpto] at h
  rw [budget, ← h, Nat.mul_div_cancel_left _ (Nat.succ_pos r)]

theorem drop (he : lcmInterval a (r + 1) = lcmInterval b (r + 1)) (hab : a < b) :
    top b r < top a r := by
  rw [← split, ← split] at he
  exact lt_of_not_ge fun h => (Nat.mul_lt_mul_of_lt_of_le (rise r hab) h
    (top_pos b r)).ne he

/-- 在同一 G 上所有起点共用同一份因数集合，包括彼此重叠的起点。 -/
theorem capacity {s : Finset ℕ} (h : ∀ a ∈ s, lcmInterval a (r + 1) = G) :
    s.card ≤ (budget r).divisors.card := by
  apply card_le_card_of_injOn (fun a => top a r)
  · exact fun a _ => Nat.mem_divisors.mpr ⟨top_dvd a r, by rw [← base]; exact (top_pos _ _).ne'⟩
  · intro a ha b hb eq
    have he := (h a ha).trans (h b hb).symm
    exact le_antisymm (le_of_not_gt fun hba => (drop he.symm hba).ne eq)
      (le_of_not_gt fun hab => (drop he hab).ne eq.symm)

/-- 第 i 项只需补上第 r 行第 i 个二项式系数。 -/
theorem entry (a : ℕ) (hi : i ≤ r) : a + i + 1 ∣ den a r * r.choose i := by
  unfold den
  rw [mul_right_comm, Nat.add_one_mul_choose_eq, ← Nat.choose_symm (by omega : i + 1 ≤ r + 1),
    show r + 1 - (i + 1) = r - i by omega, mul_comm _ ((a + r + 1).choose _), ← mul_assoc,
    Nat.choose_mul (by omega : r - i ≤ r + 1), show a + r + 1 - (r - i) = a + i + 1 by omega,
    show r + 1 - (r - i) = i + 1 by omega, mul_assoc, ← Nat.add_one_mul_choose_eq]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem extend (a r : ℕ) : (r + 1) * den a (r + 1) = (a + r + 2) * den a r := by
  unfold den
  rw [show a + (r + 1) + 1 = (a + r + 1) + 1 by omega, mul_comm (r + 1 + 1),
    ← Nat.add_one_mul_choose_eq]
  ring

theorem slide (a r : ℕ) : (a + 1) * den (a + 1) r = (a + r + 2) * den a r := by
  unfold den
  rw [show a + 1 + r + 1 = (a + r + 1) + 1 by omega, mul_left_comm,
    mul_comm (a + 1), show a + 1 = (a + r + 1) + 1 - (r + 1) by omega,
    ← Nat.choose_mul_succ_eq]
  ring

def diff (G a r : ℕ) := G / den a r

theorem pay (h : lcmInterval a (r + 1) ∣ G) : den a r * diff G a r = G :=
  Nat.mul_div_cancel' ((den_dvd a r).trans h)

theorem full (a r : ℕ) : diff (lcmInterval a (r + 1)) a r = top a r := by
  rw [diff, ← split, Nat.mul_div_cancel_left _ (pos a r)]

theorem step (h : lcmInterval a (r + 2) ∣ G) :
    diff G a r = diff G (a + 1) r + diff G a (r + 1) := by
  have h₁ : lcmInterval a (r + 1) ∣ G := by
    refine dvd_trans ?_ h
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact dvd_lcmInterval (n := a) (k := r + 2) (i := i) hl (by omega)
  have h₂ : lcmInterval (a + 1) (r + 1) ∣ G := by
    refine dvd_trans ?_ h
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact dvd_lcmInterval (n := a) (k := r + 2) (i := i) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0 < a + r + 2) (pos a r))
  rw [mul_add, mul_assoc, pay h₁, ← slide, mul_assoc, pay h₂, slide, ← extend,
    mul_assoc, pay (r := r + 1) h]
  ring

end Erdos677.PascalPeak
