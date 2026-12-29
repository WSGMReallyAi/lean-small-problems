module

public import LeanSmallProblems.Erdos677.ReturnSign

/-!
# 同时更换起点和间距的严格传递

以两组窗口值之比为比较对象。若每个对应因子的增长率都上升，而损耗比
不增加，窗口值之比严格上升。交换两组窗口就得到下降方向。
-/

@[expose] public section
namespace Erdos677.ReturnMove
open Period

variable {x y d e k t : ℕ}

theorem product (hk : 0 < k)
    (h : ∀ i, 1 ≤ i → i ≤ k → d * (y + i) < e * (x + i)) :
    prodI (x + d) k * prodI y k < prodI (y + e) k * prodI x k := by
  have hh (n : ℕ) (hn : n < k) :
      (x + d + n + 1) * (y + n + 1) < (y + e + n + 1) * (x + n + 1) := by
    nlinarith only [h (n + 1) (Nat.succ_pos _) hn]
  clear h
  induction k, hk using Nat.le_induction with
  | base => simpa [prodI] using hh 0 (by decide)
  | succ k _ ih =>
    simp only [prodI]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (y + e + k + 1)]
    exact Nat.mul_lt_mul_of_lt_of_lt (hh k (by omega)) (ih (fun n hn => hh n (by omega)))

theorem ratio (hk : 0 < k)
    (h : ∀ i, 1 ≤ i → i ≤ k → d * (y + i) < e * (x + i))
    (hf : loss (y + e) k * loss x k ≤ loss (x + d) k * loss y k) :
    lcmInterval (x + d) k * lcmInterval y k < lcmInterval (y + e) k * lcmInterval x k := by
  have hp := product hk h
  rw [← recover,← recover,← recover,← recover,mul_mul_mul_comm,
    mul_mul_mul_comm (loss (y + e) k)] at hp
  exact lt_of_not_ge (fun hn => hp.not_ge (Nat.mul_le_mul hf hn))

/-- 若新比较增长得更快，原来只要全覆盖，新比较就必增长。 -/
theorem growth (hk : 0 < k) (hr : d * (x + t + 1) < e * (x + 1))
    (hf : loss (x + t + e) k * loss x k ≤ loss (x + d) k * loss (x + t) k)
    (hc : lcmInterval x k ∣ lcmInterval (x + d) k) :
    lcmInterval (x + t) k < lcmInterval (x + t + e) k := by
  have he : d < e := by
    apply Nat.lt_of_mul_lt_mul_right (a := x + 1)
    nlinarith only [hr,Nat.zero_le (d * t)]
  have h (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ k) : d * (x + t + i) < e * (x + i) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    nlinarith only [hr,Nat.mul_le_mul_right j he.le]
  have ht := ratio hk h hf
  by_contra! hn
  exact ht.not_ge ((Nat.mul_le_mul hn (Nat.le_of_dvd (lcmInterval_pos _ _) hc)).trans_eq
    (mul_comm _ _))

/-- 若新比较增长得更慢，原来相等或下降就强制新比较严格下降。 -/
theorem decline (hk : 0 < k) (hd : d ≤ e) (hr : e * (x + k) < d * (x + t + k))
    (hf : loss (x + d) k * loss (x + t) k ≤ loss (x + t + e) k * loss x k)
    (hc : lcmInterval (x + d) k ≤ lcmInterval x k) :
    lcmInterval (x + t + e) k < lcmInterval (x + t) k := by
  have h (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ k) : e * (x + i) < d * (x + t + i) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    rw [hj] at hr
    nlinarith only [hr,Nat.mul_le_mul_right j hd]
  have ht := ratio hk h hf
  by_contra! hn
  exact ht.not_ge ((Nat.mul_le_mul hc hn).trans_eq (mul_comm _ _))

end Erdos677.ReturnMove
