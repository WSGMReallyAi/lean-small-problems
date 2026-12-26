module

public import LeanSmallProblems.Erdos677.ProbeFamily
public import LeanSmallProblems.Erdos677.ChooseResidue
public import LeanSmallProblems.Erdos677.JointHeight
public import LeanSmallProblems.Erdos677.WindowFailure

/-!
# 全表通过与正反窗口的严格区分

右段第一项取左段的最小公倍数。二项式平移同余保证全表通过，还可以同时
安排任意有限组事先指定的精度和尺度，但正反零阶窗口都能识别该族。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Finset Period Packets Alignment.Sieve Auxiliary
open scoped Nat

variable {m n k B Q : ℕ}

theorem gap_first (hb : lcmInterval m k = lcmInterval n k * B) :
    gap m n k = B ∧ gap n m k = 1 := by
  have hd : lcmInterval n k ∣ lcmInterval m k := ⟨B,hb⟩
  rw [gap,gap,common,common,Nat.gcd_eq_right hd,Nat.gcd_eq_left hd,
    Nat.div_self (lcmInterval_pos _ _),hb,Nat.mul_div_cancel_left _ (lcmInterval_pos _ _)]
  exact ⟨rfl,rfl⟩

theorem gap_mod (hb : lcmInterval m k = lcmInterval n k * B) (hu : B ≡ 1 [MOD Q]) :
    Q ∣ Nat.dist (gap m n k) (gap n m k) := by
  obtain ⟨h₁,h₂⟩ := gap_first hb
  rw [h₁,h₂,Nat.dist]
  exact dvd_add hu.symm.dvd' hu.dvd'

/-- 不用预先限定周期系数，也不要求起点有序。 -/
theorem grid_gap (hk : 0 < k) (he : m + 1 = lcmInterval n k) :
    Signal.total m n k ∣ Nat.dist (gap m n k) (gap n m k) := by
  cases k with
  | zero => omega
  | succ r =>
    have hl : Nat.lcmUpto r ∣ m+1 := by
      rw [he]
      exact (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ _)).trans (Signal.base_dvd _ _)
    have hb := ratio_first hl
    rw [he] at hb
    apply gap_mod hb
    apply choose_residue
    have hf := Signal.full_mass m n (r+1)
    rw [Nat.gcd_eq_right (show lcmInterval n (r+1) ∣ lcmInterval m (r+1) from ⟨_,hb⟩)] at hf
    exact (Nat.mul_dvd_mul_right (Nat.lcmUpto_dvd_lcmUpto (Nat.le_succ r)) _).trans hf.dvd

/-- 任意满足首项条件的分离区间，整张原格子表必通过。 -/
theorem grid_first (hk : 0 < k) (hm : n + k < m) (he : m + 1 = lcmInterval n k) :
    Height.allFit m n k := by
  have ht := JointHeight.linear_iff (S := grid k) (I := ∅) hm Subset.rfl (by simp)
  apply (ht.mpr ?_).1
  apply dvd_trans _ (grid_gap hk he)
  unfold JointHeight.effective modulus Signal.total
  simp only [Finset.lcm_empty,Nat.lcm_one_right]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- 任何固定的尺度族可用一个公共倍数 Q 包含。 -/
theorem scale_of_ratio (hb : lcmInterval m k = lcmInterval n k * B)
    (hu : B ≡ 1 [MOD Q]) {Z : ℕ} (hz : Z ∣ Q) :
    (scale m n k Z).ok (coef n m k) (coef m n k) := by
  have hp : prodI m k * coef n m k = prodI n k * coef m n k * B := by
    rw [gap_product m n k,gap_product n m k,(gap_first hb).1,(gap_first hb).2,
      Nat.gcd_comm (loss n k),show common n m k = common m n k from Nat.gcd_comm _ _]
    ring
  rw [scale_iff,hp]
  simpa only [mul_one] using (hu.of_dvd hz).mul_left (prodI n k * coef m n k)

/-- 有限精度、固定尺度与整表可同时通过，正反窗口却各自失败。 -/
theorem separation {T : Finset (ℕ × ℕ)} (hk : 3 ≤ k) (hq : 0 < Q)
    (ht : ∀ z ∈ T, z.1.Prime) (N : ℕ) :
    ∃ m n : ℕ, N ≤ n ∧ n + k < m ∧ m + 1 = lcmInterval n k ∧
      coef n m k = 1 ∧ coef m n k = k - 1 ∧ Height.localPass m n k ∧
      (∀ z ∈ T, probe m n k z.1 z.2) ∧
      (∀ Z, Z ∣ Q → (scale m n k Z).ok (coef n m k) (coef m n k)) ∧
      (¬ ((Query.forward true 0 0).read m n k).ok (coef n m k) (coef m n k)) ∧
      (¬ ((Query.backward true 0 0).read m n k).ok (coef n m k) (coef m n k)) ∧
      lcmInterval n k ∣ lcmInterval m k ∧ (k - 1)! * common m n k < (m + 1) ^ k ∧
      lcmInterval m k ≠ lcmInterval n k := by
  let R := T.lcm fun z ↦ z.1 ^ z.2
  have hr : 0 < R := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun z hz ↦
    (pow_pos (ht z hz).pos _).ne')
  obtain ⟨m,n,B,hn,hm,he,ha,hb,hd,hu,hw,hne⟩ :=
    family_mod hk (Nat.lcm_pos hq hr) (N+k)
  have hh := windows_fail hk (by omega) hm he.symm.dvd
  refine ⟨m,n,by omega,hm,he,ha,hb,⟨by omega,grid_first (by omega) hm he⟩,
    ?_,?_,?_,?_,⟨B,hd⟩,hw,hne⟩
  · exact fun z hz ↦ probe_of_ratio hd
      (hu.of_dvd ((Finset.dvd_lcm hz).trans (Nat.dvd_lcm_right _ _)))
  · exact fun _ hz ↦ scale_of_ratio hd (hu.of_dvd (Nat.dvd_lcm_left _ _)) hz
  · rw [ha,hb]
    exact hh.1
  · rw [ha,hb]
    exact hh.2

end Erdos677.HeightProbe
