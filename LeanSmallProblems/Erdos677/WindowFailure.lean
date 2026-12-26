module

public import LeanSmallProblems.Erdos677.WindowProbe

/-!
# 右段首项含有左段最小公倍数时的双窗口障碍

两个零阶窗口的模数可分别由左段首、末项还原。
利用末两项互素得到同时失败的充分条件。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Auxiliary Diagonal

variable {m n k A B : ℕ}

theorem forward_iff :
    ((Query.forward true 0 0).read m n k).ok A B ↔
      (residual (m - n) n k : ℤ) ∣ (B : ℤ) - A := by
  simp [Query.read,Probe.ok,Recurrence.f,sub_eq_add_neg,add_comm]

theorem backward_iff :
    ((Query.backward true 0 0).read m n k).ok A B ↔
      (residual (m + n + k + 1) n k : ℤ) ∣ (B : ℤ) - (-1 : ℤ)^k * A := by
  simp [Query.read,Probe.ok,Recurrence.f,sub_eq_add_neg,add_comm,neg_mul]

theorem window_common (hk : 0 < k) (hm : n ≤ m) (hd : lcmInterval n k ∣ m + 1) :
    common (m - n) n k = n + 1 ∧ common (m + n + k + 1) n k = n + k := by
  have ha : n+1 ∣ lcmInterval n k := dvd_lcmInterval (by omega) (by omega)
  have hb : n+k ∣ lcmInterval n k := dvd_lcmInterval (by omega) le_rfl
  constructor
  · unfold common
    apply Nat.dvd_antisymm
    · have h := Nat.dvd_sub ((Nat.gcd_dvd_right (m-n) _).trans hd)
        (Nat.gcd_dvd_left _ _)
      rwa [show m+1-(m-n) = n+1 by omega] at h
    apply Nat.dvd_gcd _ ha
    rw [show m-n = m+1-(n+1) by omega]
    exact Nat.dvd_sub (ha.trans hd) dvd_rfl
  · unfold common
    apply Nat.dvd_antisymm
    · have h := Nat.dvd_sub (Nat.gcd_dvd_left (m+n+k+1) (lcmInterval n k))
        ((Nat.gcd_dvd_right _ _).trans hd)
      rwa [show m+n+k+1-(m+1) = n+k by omega] at h
    apply Nat.dvd_gcd _ hb
    rw [show m+n+k+1 = m+1+(n+k) by omega]
    exact dvd_add (hb.trans hd) dvd_rfl

theorem window_products (hk : 0 < k) (hm : n ≤ m) (hd : lcmInterval n k ∣ m + 1) :
    (n + 1) * residual (m - n) n k = m - n ∧
    (n + k) * residual (m + n + k + 1) n k = m + n + k + 1 := by
  obtain ⟨h₁,h₂⟩ := window_common hk hm hd
  exact ⟨by rw [← h₁,Diagonal.factor],by
    calc
      _ = common (m+n+k+1) n k * residual (m+n+k+1) n k := by rw [h₂]
      _ = _ := Diagonal.factor _ _ _⟩

private lemma adjacent (hk : 2 ≤ k) (hd : lcmInterval n k ∣ m + 1) :
    (n + k) * (n + k - 1) ∣ m + 1 := by
  have hc : (n+k).Coprime (n+k-1) := (Nat.coprime_self_sub_right (by omega : 1 ≤ n+k)).mpr
    (by simp)
  apply dvd_trans _ hd
  exact hc.mul_dvd_of_dvd_of_dvd (dvd_lcmInterval (by omega) le_rfl)
    (dvd_lcmInterval (by omega) (by omega))

theorem window_lower (hk : 2 ≤ k) (hm : n ≤ m) (hd : lcmInterval n k ∣ m + 1) :
    n + k - 1 ≤ residual (m - n) n k ∧ n + k ≤ residual (m + n + k + 1) n k := by
  have h := Nat.le_of_dvd (Nat.succ_pos _) (adjacent hk hd)
  obtain ⟨h₁,h₂⟩ := window_products (by omega) hm hd
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [h₁]
    have := (Nat.mul_le_mul_left (n+k) (show n+1 ≤ n+k-1 by omega)).trans h
    nlinarith [show m-n+n = m by omega]
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+k)
    rw [h₂]
    nlinarith [show n+k-1+1 = n+k by omega]

theorem windows_fail_of_small (hk : 2 ≤ k) (hm : n ≤ m) (hd : lcmInterval n k ∣ m + 1)
    (hab : A < B) (hf : B - A < n + k - 1) (hb : A + B < n + k) :
    ¬ ((Query.forward true 0 0).read m n k).ok A B ∧
    ¬ ((Query.backward true 0 0).read m n k).ok A B := by
  obtain ⟨h₁,h₂⟩ := window_lower hk hm hd
  rw [forward_iff,backward_iff,Int.natCast_dvd,Int.natCast_dvd]
  constructor
  · intro h
    have := Nat.le_of_dvd (by omega : 0 < ((B:ℤ)-A).natAbs) h
    omega
  · intro h
    rcases neg_one_pow_eq_or ℤ k with he|he <;> rw [he] at h
    · rw [one_mul] at h
      have := Nat.le_of_dvd (by omega : 0 < ((B:ℤ)-A).natAbs) h
      omega
    · rw [neg_mul,one_mul] at h
      have := Nat.le_of_dvd (by omega : 0 < ((B:ℤ)- -A).natAbs) h
      omega

theorem windows_fail (hk : 3 ≤ k) (hn : k ≤ n) (hm : n + k < m)
    (hd : lcmInterval n k ∣ m + 1) :
    ¬ ((Query.forward true 0 0).read m n k).ok 1 (k - 1) ∧
    ¬ ((Query.backward true 0 0).read m n k).ok 1 (k - 1) :=
  windows_fail_of_small (by omega) (by omega) hd (by omega) (by omega) (by omega)

/-- 在 (1,k−1) 下，正窗恒失败。反窗的唯一通过点在左起点为零的边界。 -/
theorem windows_classify (hk : 3 ≤ k) (hm : n ≤ m) (hd : lcmInterval n k ∣ m + 1) :
    ¬ ((Query.forward true 0 0).read m n k).ok 1 (k - 1) ∧
    (((Query.backward true 0 0).read m n k).ok 1 (k - 1) ↔ m = 5 ∧ n = 0 ∧ k = 3) := by
  obtain ⟨h₁,h₂⟩ := window_lower (by omega) hm hd
  have hu := (window_products (by omega) hm hd).2
  rw [forward_iff,backward_iff,Int.natCast_dvd,Int.natCast_dvd,Nat.cast_one,mul_one]
  constructor
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  constructor
  · intro h
    have hv : (-1 : ℤ) ^ k = -1 := by
      rcases neg_one_pow_eq_or ℤ k with he | he
      · rw [he] at h
        have := Nat.le_of_dvd (by omega) h
        omega
      exact he
    rw [hv] at h
    have := Nat.le_of_dvd (by omega) h
    have hn : n = 0 := by omega
    have hr : residual (m+n+k+1) n k = k := by omega
    rw [hr,hn,zero_add] at hu
    have hv' : k-2 ∣ m+1 :=
      (dvd_lcmInterval (by omega : n < k-2) (by omega : k-2 ≤ n+k)).trans hd
    have he : m+1 - (k-2)*(k+1) = 2 := by
      have hh : m+1 = (k-2)*(k+1) + 2 := by nlinarith [show k-2+2 = k by omega]
      omega
    have hd₂ : k-2 ∣ 2 := by
      simpa only [he] using Nat.dvd_sub hv' (dvd_mul_right (k-2) (k+1))
    have := Nat.le_of_dvd (by decide : 0 < 2) hd₂
    have hn₄ : k ≠ 4 := by intro h₄; rw [h₄] at hv; norm_num at hv
    have hk₃ : k = 3 := by omega
    rw [hk₃] at hu
    omega
  · rintro ⟨h₅,hn,h₃⟩
    have hr : residual (m+n+k+1) n k = 3 := by
      rw [show n+k = 3 by omega] at hu
      omega
    rw [hr,h₃]
    norm_num

end Erdos677.HeightProbe
