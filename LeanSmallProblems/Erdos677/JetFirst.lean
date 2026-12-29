module

public import LeanSmallProblems.Erdos677.JetStopping

/-!
# 加回全表大小后，第一阶已经是准确判定

共同因子必须在末项的一半以内出现。解析输入只用到两处
lcm(1,...,r) ^ 2 < 8 ^ r，保留为明示前提。高处不需要解析输入。
本文件没有假设第一阶必然失败。
-/

@[expose] public section
namespace Erdos677.JetFirst
open Finset Period PeakFamily PeakUnit Alignment.Sieve JetStopping
open scoped Nat

variable {m n k a : ℕ}

/-- 全部共同素数幂都不超过末项的一半。 -/
theorem half (hm : n + k ≤ m) : common m n k ∣ Nat.lcmUpto ((m + k) / 2) := by
  rw [common, ← MatrixLaw.full m k, ← MatrixLaw.full n k,
    ← MatrixLaw.rectangle m n (Subset.refl (Ioc 0 k)) (Subset.refl (Ioc 0 k))]
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨hi, hj⟩ := mem_product.mp hz
  obtain ⟨_, hi⟩ := mem_Ioc.mp hi
  obtain ⟨hj, hj'⟩ := mem_Ioc.mp hj
  have hp : 0 < z.1 := (mem_Ioc.mp (mem_product.mp hz).1).1
  have hx : 0 < n + z.2 := by omega
  have hd := Nat.gcd_dvd_right (m + z.1) (n + z.2)
  have ha := Nat.le_of_dvd hx hd
  have hb := Nat.le_of_dvd (by omega : 0 < m + z.1 - (n + z.2))
    (Nat.dvd_sub (Nat.gcd_dvd_left _ _) hd)
  unfold Packets.cell
  exact Cross.upto (Nat.gcd_pos_of_pos_right _ hx) (by omega)

theorem floor (hk : 0 < k) (ha : prodI m k ≤ (k - 1)! * common m n k) :
    k * (m + k).choose k ≤ common m n k := by
  rw [prodI_eq_factorial_mul_choose, ← Nat.mul_factorial_pred hk.ne',
    mul_comm k, mul_assoc] at ha
  exact Nat.le_of_mul_le_mul_left ha (Nat.factorial_pos _)

/-- 参数 a 可以取末项的一半，也可取任意更小非负整数。 -/
theorem grow (hk : 4 ≤ k) (hm : k ≤ m) (ha : prodI m k ≤ (k - 1)! * common m n k)
    (h : 2 * a ≤ m + k) :
    (4 * a) ^ k < k ^ k * common m n k := by
  have hp : 0 < k := by omega
  have hu := QuotientHeights.compare (a := k) (b := m) (u := a) (v := k) k
    (fun i hi => by
      have hh := (mem_Ioc.mp hi).2
      nlinarith [Nat.mul_le_mul_left k h, Nat.mul_le_mul_left (m - k) hh,
        congrArg (· * i) (Nat.sub_add_cancel hm), congrArg (· * k) (Nat.sub_add_cancel hm),
        Nat.mul_le_mul_left i h])
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at hu
  by_cases h0 : a = 0
  · rw [h0, mul_zero, zero_pow hp.ne']
    exact Nat.mul_pos (pow_pos hp k) (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))
  calc
    _ = a ^ k * 4 ^ k := by rw [mul_comm 4, mul_pow]
    _ < a ^ k * (k * k.centralBinom) :=
      Nat.mul_lt_mul_of_pos_left (Nat.four_pow_lt_mul_centralBinom k hk) (by positivity)
    _ = k * (a ^ k * k.centralBinom) := by ring
    _ ≤ k * (k ^ k * (m + k).choose k) := Nat.mul_le_mul_left k hu
    _ = k ^ k * (k * (m + k).choose k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (floor hp ha)

/-- 半末项若不超过两倍长度，会与共同支撑的上界相矛盾。 -/
theorem far (hk : 4 ≤ k) (hm : n + k ≤ m) (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hc : Nat.lcmUpto ((m + k) / 2) ^ 2 ≤ 8 ^ ((m + k) / 2)) :
    2 * k < (m + k) / 2 := by
  let a := (m + k) / 2
  have hu := grow hk (by omega : k ≤ m) ha (show 2 * a ≤ m + k by omega)
  have hv : common m n k ^ 2 ≤ 8 ^ a :=
    (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.lcmUpto_pos _) (half hm)) 2).trans hc
  by_contra! hn
  have hl := QuotientHeights.first (by omega : 0 < k) (show a - k ≤ k by omega)
  rw [Nat.sub_add_cancel (show k ≤ a by omega)] at hl
  have hs : 2 ^ (a + k) < common m n k := by
    apply Nat.lt_of_mul_lt_mul_left (a := k ^ k)
    calc
      _ = 4 ^ k * (2 ^ (a - k) * k ^ k) := by
        rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← mul_assoc, ← pow_add,
          show 2 * k + (a - k) = a + k by omega, mul_comm]
      _ ≤ 4 ^ k * a ^ k := Nat.mul_le_mul_left _ hl
      _ < _ := by rwa [← mul_pow]
  apply (not_lt_of_ge hv)
  calc
    _ = 2 ^ (3 * a) := by rw [pow_mul]; rfl
    _ ≤ 2 ^ ((a + k) * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < _ := by rw [pow_mul]; exact Nat.pow_lt_pow_left hs (by decide)

theorem large (hk : 4 ≤ k) (hm : n + k ≤ m) (ha : prodI m k ≤ (k - 1)! * common m n k)
    (hc : 2 * a ≤ m + k) (hl : Nat.lcmUpto k ^ 2 ≤ (4 * (a / k)) ^ k) :
    Nat.lcmUpto k ^ 2 ≤ common m n k := by
  have h := grow hk (by omega : k ≤ m) ha hc
  apply hl.trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k ^ k from pow_pos (by omega) _)
  refine le_trans ?_ h.le
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left 4 (Nat.mul_div_le _ _)

lemma small (hk : 0 < k) (ht : k < 4) (hm : n + k ≤ m)
    (ha : prodI m k ≤ (k - 1)! * common m n k) :
    Nat.lcmUpto k ^ 2 ≤ k * common m n k := by
  have h := (Nat.mul_le_mul_left k (Nat.choose_le_choose k (by omega : 2 * k ≤ m + k))).trans
    (floor hk ha)
  rw [← Nat.centralBinom] at h
  have hu : Nat.lcmUpto k ≤ k ! := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.lcmUpto_dvd_factorial k)
  by_cases h1 : k = 1
  · subst k
    exact (Nat.pow_le_pow_left hu 2).trans (by simpa using
      (show 1 ≤ common m n 1 from Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)))
  have hv : k ! ≤ k * 2 := by
    rw [← Nat.mul_factorial_pred hk.ne']
    exact Nat.mul_le_mul_left k (Nat.factorial_le (show k - 1 ≤ 2 by omega))
  have hb := Nat.choose_le_centralBinom 1 k
  rw [Nat.choose_one_right] at hb
  exact (Nat.pow_le_pow_left (hu.trans hv) 2).trans
    (by nlinarith [Nat.mul_le_mul_left (k * k) (show 4 ≤ k.centralBinom by omega),
      Nat.mul_le_mul_left k h])

theorem first (hk : 0 < k) (hm : n + k ≤ m)
    (hs : prodI m k ≤ (k - 1)! * common m n k → Nat.lcmUpto k ^ 2 ≤ k * common m n k) :
    (prodI m k ≤ (k - 1)! * common m n k ∧ allAt m n k 1) ↔
      lcmInterval m k = lcmInterval n k := by
  rw [← compare (D := 1) (h := 1) (by decide), collapse (by decide)]
  simp only [show 1 + 1 - 1 = (1:ℕ) by decide, pow_one, defect]
  constructor
  · rintro ⟨ha, hd⟩
    have ht := hs ha
    rw [← total, ← mass, sq, mul_left_comm k] at ht
    have hb := Nat.le_of_mul_le_mul_left ht (Nat.lcmUpto_pos _)
    have hu := HeightProbe.dist_lt hk hm (D := 1) (by simpa using ha) (by simpa using hb)
    exact HeightProbe.dist_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt hd hu)
  intro he
  have hh := prod_le_of_lcmInterval_eq hk he
  rw [prod_Ioc_eq_prodI] at hh
  refine ⟨?_, (HeightProbe.dist_zero_iff.mpr he).symm ▸ dvd_zero _⟩
  rwa [common, he,Nat.gcd_self]

/-- 解析输入保留为两个显式数值不等式，分别用在 k 和半末项处。 -/
theorem uniform (hk : 0 < k) (hm : n + k ≤ m)
    (hl : Nat.lcmUpto k ^ 2 ≤ 8 ^ k)
    (hc : Nat.lcmUpto ((m + k) / 2) ^ 2 ≤ 8 ^ ((m + k) / 2)) :
    (prodI m k ≤ (k - 1)! * common m n k ∧ allAt m n k 1) ↔
      lcmInterval m k = lcmInterval n k := by
  apply first hk hm
  intro ha
  by_cases ht : k < 4
  · exact small hk ht hm ha
  have hh := far (by omega) hm ha hc
  have h := large (by omega) hm ha (a := 2 * k) (by omega)
    (by rwa [Nat.mul_div_cancel _ hk])
  exact h.trans (Nat.le_mul_of_pos_left _ hk)

/-- 高处只用库内的初等上界。 -/
theorem high (hk : 0 < k) (hm : n + k ≤ m) (hh : 7 * k ≤ m) :
    (prodI m k ≤ (k - 1)! * common m n k ∧ allAt m n k 1) ↔
      lcmInterval m k = lcmInterval n k := by
  apply first hk hm
  intro ha
  by_cases ht : k < 4
  · exact small hk ht hm ha
  have h := large (by omega) hm ha (a := 4 * k) (by omega) (by
    rw [Nat.mul_div_cancel _ hk]
    exact (Nat.pow_le_pow_left (lcmUpto_le_four_pow _) 2).trans
      (by rw [← pow_mul, mul_comm k, pow_mul]; exact le_rfl))
  exact h.trans (Nat.le_mul_of_pos_left _ hk)

end Erdos677.JetFirst
