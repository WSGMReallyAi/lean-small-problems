module

public import LeanSmallProblems.Erdos677.RelaySplit

/-!
# 两边共用大小约束时，代表只能是同一个

先在 a 处确定 A。另一处 x 只要求晚段满足以 A 为基准的大小门槛，
不要求 x 处的早段为 A。模 A/k 的同余就足以令 x = a。
-/

@[expose] public section
namespace Erdos677.RelayJoin

variable {k a n x d D Q : ℕ}

theorem lower (hk : 2 ≤ k) (n : ℕ) :
    (n + 1 + k) * n < lcmInterval n k := by
  let t := n + (k - 1)
  have hp : t.Coprime (t + 1) := by rw [Nat.coprime_self_add_right]; simp
  have hh : t * (t+1) ∣ lcmInterval n k :=
    hp.mul_dvd_of_dvd_of_dvd (dvd_lcmInterval (by unfold t; omega) (by unfold t; omega))
      (dvd_lcmInterval (by unfold t; omega) (by unfold t; omega))
  apply lt_of_lt_of_le _ (Nat.le_of_dvd (lcmInterval_pos _ _) hh)
  rw [show t + 1 = n + k by unfold t; omega,show t = n + (k - 1) by rfl]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj,show 2 + j - 1 = 1 + j by omega]
  nlinarith

theorem bounded (hk : 2 ≤ k) (hc : k * lcmInterval n k ≤ (n + 1 + k) * D) :
    k * n < D := by
  have h := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lower hk n) (by omega : 0 < k)) hc
  rw [mul_left_comm] at h
  exact lt_of_mul_lt_mul_left' h

theorem units (hk : 2 ≤ k) (a : ℕ) :
    k * (lcmInterval a k / k) = lcmInterval a k ∧ a < lcmInterval a k / k := by
  have he := Nat.mul_div_cancel' (show k ∣ lcmInterval a k from
    (Cross.upto (by omega : 0 < k) le_rfl).trans (Signal.base_dvd _ _))
  refine ⟨he,?_⟩
  apply lt_of_mul_lt_mul_left' (a := k)
  rw [he]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) (lower hk _)

theorem glue (hk : 2 ≤ k) (hq : lcmInterval a k ≤ k * Q) (he : x ≡ a [MOD Q])
    (hc : k * lcmInterval (x + d) k ≤ (x + d + 1 + k) * lcmInterval a k) :
    x = a := by
  have hx : k * (x + d) < k * Q := (bounded hk hc).trans_le hq
  have ha : k * a < k * Q :=
    (lt_of_le_of_lt (Nat.mul_le_mul_right a (by omega)) (lower hk _)).trans_le hq
  have hb : x + d < Q := lt_of_mul_lt_mul_left' hx
  exact he.eq_of_lt_of_lt (by omega) (lt_of_mul_lt_mul_left' ha)

/-- 即使允许分别选取覆盖和大小两个代表，只要保留共同尺度就能合并。 -/
theorem criterion (hk : 2 ≤ k) :
    lcmInterval a k = lcmInterval (a + d) k ↔
      lcmInterval a k ∣ lcmInterval (a + d) k ∧
      ∃ x, x ≡ a [MOD lcmInterval a k / k] ∧
        lcmInterval (x + d) k ≤ lcmInterval x k ∧
        k * lcmInterval (x + d) k ≤ (x + d + 1 + k) * lcmInterval a k := by
  constructor
  · intro h
    refine ⟨h.dvd,a,Nat.ModEq.refl _,h.ge,?_⟩
    rw [← h]
    exact Nat.mul_le_mul_right _ (by omega)
  rintro ⟨hd,x,hx,hl,hc⟩
  have he := glue hk (units hk a).1.ge hx hc
  rw [he] at hl
  exact Nat.le_antisymm (Nat.le_of_dvd (lcmInterval_pos _ _) hd) hl

end Erdos677.RelayJoin
