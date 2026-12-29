module

public import LeanSmallProblems.Erdos677.LeadRough

/-!
# 不预设整除的方向上界和二倍带

若共享部分已满足全表大小，可以直接删除精确命中的项。
最后的二倍带排除把实数估计及素数间隔写成显式输入。
-/

@[expose] public section
namespace Erdos677.LeadBand
open Finset Period Erdos677.Alignment Erdos677.Alignment.Sieve
open scoped Nat

variable {m n k s t a H : ℕ}

theorem direction (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (ha : a = Alignment.count m n k s t) (hb : a ≤ H) (hh : spans m n k s t H) :
    common m n k ∣ Nat.lcmUpto H * (start m n s t + a).choose a := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) h₁
  obtain ⟨y,hy,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) h₂
  apply (Nat.dvd_gcd h₁ h₂).trans
  by_cases h : t*x = s*y
  · obtain ⟨z,rfl⟩ := hc.dvd_of_dvd_mul_left (show s ∣ t*x by rw [h]; exact dvd_mul_right _ _)
    have hz : t*z = y := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_left_comm,h])
    subst y
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp ((hit hs ht rfl ha).mpr ⟨hx,hy⟩)
    rw [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]
    exact (dvd_lcmInterval hz₁ hz₂).trans ((interval_dvd _ _).trans
      (Nat.mul_dvd_mul_right (Nat.lcmUpto_dvd_lcmUpto hb) _))
  exact dvd_mul_of_dvd_left (Alignment.outside hh x hx y hy h) _

theorem size (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (ha : a = Alignment.count m n k s t) (hb : a ≤ H) (hh : spans m n k s t H)
    (he : prodI m k ≤ (k - 1)! * common m n k) :
    ((m + 1) ^ (k - a) * s ^ a) * a ! ≤ (k - 1)! * Nat.lcmUpto H := by
  let u := start m n s t
  have hd := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos H)
    (Nat.choose_pos (by omega : a ≤ u + a))) (direction hs ht hc ha hb hh)
  obtain ⟨h₁,h₂⟩ := Alignment.split hs (fun _ hz => ((hit hs ht rfl ha).mp hz).1)
  have hu : (m + 1) ^ (k - a) ≤ ∏ x ∈ off m k s u a, x := by
    rw [← h₁,← prod_const]
    exact prod_le_prod fun x hx => (mem_Ioc.mp (mem_sdiff.mp hx).1).1
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : a ≤ u + a))
  rw [mul_assoc,← prodI_eq_factorial_mul_choose,mul_assoc (k - 1)!]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans
    (h₂ ▸ he.trans (Nat.mul_le_mul_left _ hd))

theorem geometry (hk : 2 ≤ k) (hl : 2 * n ≤ m + k) (hr : m ≤ 2 * n + 2 * k)
    (ha : a = Alignment.count m n k 2 1) :
    2 * a ≤ k + 1 ∧ a < k ∧ a ≤ k + 2 * (k - a) - 1 ∧
      spans m n k 2 1 (k + 2 * (k - a) - 1) := by
  simp only [Alignment.count,start,Nat.div_one] at ha
  simp only [spans,one_mul]
  omega

theorem band (hk : 2 ≤ k) (hl : 2 * n ≤ m + k) (hr : m ≤ 2 * n + 2 * k)
    (ha : a = Alignment.count m n k 2 1) (he : prodI m k ≤ (k - 1)! * common m n k) :
    ((m + 1) ^ (k - a) * 2 ^ a) * a ! ≤
      (k - 1)! * Nat.lcmUpto (k + 2 * (k - a) - 1) := by
  obtain ⟨_,_,hb,hh⟩ := geometry hk hl hr ha
  exact size (by decide) (by decide) (by decide) ha hb hh he

theorem odd (hk : 2 ≤ k) (hl : 2 * n ≤ m + k) (hr : m ≤ 2 * n + 2 * k)
    (ha : a = Alignment.count m n k 2 1) (he : lcmInterval m k = lcmInterval n k)
    {x : ℕ} (hx : x ∈ Ioc m (m + k)) (ho : ¬ 2 ∣ x) :
    x ∣ Nat.lcmUpto (k + 2 * (k - a) - 1) := by
  obtain ⟨_,_,_,hh⟩ := geometry hk hl hr ha
  have hd := dvd_lcmInterval (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
  rw [he] at hd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hv
  by_cases he0 : e = 0
  · simp [he0]
  obtain ⟨y,hy,hy'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero he0) (hv.trans hd)
  exact (Nat.dvd_gcd hv hy').trans (Alignment.outside hh x hx y hy (by omega))

theorem finish (hk : 2 ≤ k) (hm : n + k ≤ m) (hl : 2 * n ≤ m + k)
    (short : lcmInterval m k = lcmInterval n k →
      (k ≤ 13 ∧ m ≤ 186) ∨ (14 ≤ k ∧ m < 14 * k) ∨ (18 ≤ k ∧ m < 18 * k))
    (gap : m ≤ k ^ 2 → m < 18 * k → ∃ q ∈ Ioc m (m + k), IsPrimePow q) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  rcases short he with h|h|h
  · exact erdos_677_k_le_30_n_le_100 k (by omega) (by omega) n (by omega) m hm he
  · exact erdos_677_L1 hm (gap (by nlinarith [h.1,h.2]) (by omega)) he
  · exact erdos_677_L1 hm (gap (by nlinarith [h.1,h.2]) (by omega)) he

end Erdos677.LeadBand
