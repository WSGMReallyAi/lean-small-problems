module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 仅靠方向与高度不能覆盖所有区间

这里的起点族只用于检验几何充分条件的覆盖范围。没有断言它们通过任何算术筛选。
-/

@[expose] public section
namespace Erdos677.Alignment

private lemma growth {b : ℕ} (hb : 1 ≤ b) : 2 * (b+1) * (b+2) < 4^(b+1) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

/-- 固定 k 也有任意高的两段，所有高度允许的方向都不满足 spans。 -/
theorem gap {b k : ℕ} (hb : 1 ≤ b) (hk : 2 ≤ k) :
    let q := (b + 1) * k
    let n := (b + 1) * q
    let m := (b + 2) * q
    n + k ≤ m ∧ b * k ≤ m ∧
      ∀ s t T : ℕ, 0 < t → rate s t ≤ T → (k - 1) * 4 ^ T ≤ m →
        ¬ spans m n k s t (T * k) := by
  intro q n m
  have hq : b*k < q := by unfold q; rw [add_mul,one_mul]; omega
  have hq' : k ≤ q := Nat.le_mul_of_pos_left _ (by omega)
  have he : m = n+q := by unfold m n; ring
  refine ⟨by omega,by omega,?_⟩
  intro s t T ht hr hh hw
  have hm : m < (k-1)*4^(b+1) := by
    calc
      m = k*((b+1)*(b+2)) := by unfold m q; ring
      _ ≤ (2*(k-1))*((b+1)*(b+2)) := Nat.mul_le_mul_right _ (by omega)
      _ = (k-1)*(2*(b+1)*(b+2)) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (growth hb) (by omega)
  have hl : T ≤ b := by
    by_contra! h
    exact hm.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)).trans hh)
  have hTk := Nat.mul_le_mul_right k hl
  obtain ⟨h₁,h₂⟩ := hw
  rw [mul_add,mul_add s,mul_one] at h₁
  rw [mul_add,mul_add t,mul_one] at h₂
  unfold rate at hr
  rcases le_or_gt s t with h|h
  · rw [he,mul_add t n] at h₁
    have := Nat.mul_le_mul_right n h
    have := Nat.le_mul_of_pos_left q ht
    have := Nat.le_mul_of_pos_right t (by omega : 0 < k)
    omega
  · have htn := Nat.mul_le_mul_right n (show t+1 ≤ s by omega)
    rw [add_mul,one_mul] at htn
    have htq := Nat.mul_le_mul_right q (show t ≤ b by omega)
    have hn : n = b*q+q := by unfold n; ring
    rw [he,mul_add t n] at h₂
    have := Nat.le_mul_of_pos_right s (by omega : 0 < k)
    omega

end Erdos677.Alignment
