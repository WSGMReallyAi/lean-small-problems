module

public import LeanSmallProblems.Erdos677.RayBind

/-!
# 一个格子的两个端点由本格和另一个格子共同覆盖

格子使用实际项。记 top z 为晚项除以格子公因数。一次完整补足要求
top z 在另一个公因数中出现，同时排除本格已持有的层。
-/

@[expose] public section
namespace Erdos677.PayPair
open Finset RayPairing

def board (x y k : ℕ) := Ioc x (x + k) ×ˢ Ioc y (y + k)

def pays (z w : Cell) :=
  z.1 ∣ (g z).lcm (g w) ∧ z.2 ∣ (g z).lcm (g w)

variable {x y k H a b c d : ℕ} {z w : Cell}

lemma ranges (hz : z ∈ board x y k) :
    (x < z.1 ∧ z.1 ≤ x + k) ∧ y < z.2 ∧ z.2 ≤ y + k := by
  simpa only [board,mem_product,mem_Ioc] using hz

lemma positive (hz : z ∈ board x y k) : 0 < g z :=
  Nat.gcd_pos_of_pos_right _ (Nat.zero_le x |>.trans_lt (ranges hz).1.1)

lemma order (hxy : x + k ≤ y) (hz : z ∈ board x y k) :
    0 < bot z ∧ bot z < top z := by
  obtain ⟨⟨h₁,h₂⟩,h₃,_⟩ := ranges hz
  have h := first z
  have hu := second z
  constructor
  · by_contra! he
    rw [show bot z = 0 by omega,zero_mul] at h
    omega
  exact lt_of_mul_lt_mul_right (by rw [first,second]; omega : bot z * g z < top z * g z)
    (Nat.zero_le _)

lemma obtained (hz : 0 < g z) (hd : a * g z ∣ (g z).lcm (g w)) :
    a * (g z).gcd (g w) ∣ g w := by
  have h := Nat.mul_dvd_mul_left ((g z).gcd (g w)) hd
  rw [Nat.gcd_mul_lcm,← mul_assoc,mul_comm _ a,mul_comm _ (g z),Nat.mul_dvd_mul_iff_left hz] at h
  exact h

lemma paid (hz : 0 < g z) (hd : pays z w) : top z ∣ g w := by
  apply dvd_trans (dvd_mul_right (top z) ((g z).gcd (g w)))
  exact obtained hz (by rw [second]; exact hd.2)

lemma short (ha : a ∣ c) (hb : a ∣ d) (hn : c ≠ d)
    (hc : y < c ∧ c ≤ y + k) (hd : y < d ∧ d ≤ y + k) : a ≤ k - 1 := by
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
  omega

lemma small (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (hd : pays z w) (hn : z.2 ≠ w.2) : top z ≤ k - 1 :=
  short ⟨_,(second z).symm⟩ ((paid (positive hz) hd).trans (Nat.gcd_dvd_left _ _))
    hn (ranges hz).2 (ranges hw).2

theorem bound (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (hd : pays z w) (hk : k - 1 ≤ H) (hh : y + k ≤ H * (x + 1)) : top z ≤ H := by
  by_cases hn : z.2 = w.2
  · have he : z.1 ∣ z.2 := hd.1.trans (Nat.lcm_dvd (Nat.gcd_dvd_left _ _)
      (hn.symm ▸ (show g w ∣ w.2 from Nat.gcd_dvd_left _ _)))
    have hg : g z = z.1 := Nat.gcd_eq_right he
    apply le_of_mul_le_mul_right _ (positive hz)
    rw [second,hg]
    exact ((ranges hz).2.2.trans hh).trans (Nat.mul_le_mul_left _ (ranges hz).1.1)
  exact (small hz hw hd hn).trans hk

lemma aligned (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (he : top z * w.1 = bot z * w.2) : top z = top w := by
  have h := (Nat.mul_right_cancel (positive hw) (show top z * bot w * g w =
      bot z * top w * g w by rw [mul_assoc,first,mul_assoc,second,he]))
  apply Nat.dvd_antisymm
  · apply (primitive (Nat.zero_le x |>.trans_lt (ranges hz).1.1)).dvd_of_dvd_mul_left
    rw [← h]
    exact dvd_mul_right _ _
  apply (primitive (Nat.zero_le x |>.trans_lt (ranges hw).1.1)).dvd_of_dvd_mul_right
  rw [h]
  exact dvd_mul_left _ _

lemma off (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (hn : top z * w.1 ≠ bot z * w.2) : g w ≤ (k - 1) * (top z + bot z) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ranges hz
  obtain ⟨⟨h₅,h₆⟩,h₇,h₈⟩ := ranges hw
  have h : top z * z.1 = bot z * z.2 := equal z
  have h₉ := Nat.mul_le_mul_left (top z) (show w.1 ≤ z.1 + (k - 1) by omega)
  have h₁₀ := Nat.mul_le_mul_left (top z) (show z.1 ≤ w.1 + (k - 1) by omega)
  have h₁₁ := Nat.mul_le_mul_left (bot z) (show w.2 ≤ z.2 + (k - 1) by omega)
  have h₁₂ := Nat.mul_le_mul_left (bot z) (show z.2 ≤ w.2 + (k - 1) by omega)
  simp only [mul_add,mul_comm _ (k - 1)] at h₉ h₁₀ h₁₁ h₁₂
  have hl : g w ∣ top z * w.1 := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hr : g w ∣ bot z * w.2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  rw [mul_add]
  rcases lt_or_gt_of_ne hn with ht|ht
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.dvd_sub hr hl)
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) (Nat.dvd_sub hl hr)
  omega

theorem separation (hxy : x + k ≤ y) (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (hh : 2 * (k - 1) * (top z * top w) ≤ y) :
    top z * w.1 = bot z * w.2 := by
  by_contra hn
  have h := Nat.mul_le_mul_left (top w) ((off hz hw hn).trans
    (Nat.mul_le_mul_left (k - 1) (show top z + bot z ≤ 2 * top z by
      have := order hxy hz
      omega)))
  rw [second,show top w * ((k - 1) * (2 * top z)) = 2 * (k - 1) * (top z * top w) by ring] at h
  exact (not_lt_of_ge (h.trans hh)) (ranges hw).2.1

lemma strict (hxy : x + k ≤ y) (hz : z ∈ board x y k) : 1 < top z := by
  have := order hxy hz
  omega

lemma growth {n : ℕ} (hz : 0 < g z) (hd : pays z w)
    (ht : top z ^ n ∣ g z) : top z ^ (n + 1) ∣ g w := by
  have h : top z * (g z).gcd (g w) ∣ g w := obtained hz (by rw [second]; exact hd.2)
  induction n with
  | zero => simpa using paid hz hd
  | succ n ih =>
    rw [pow_succ']
    exact (Nat.mul_dvd_mul_left _ (Nat.dvd_gcd ht
      (ih ((pow_dvd_pow _ (Nat.le_succ n)).trans ht)))).trans h

lemma distinct (hxy : x + k ≤ y) (hz : z ∈ board x y k) (hd : pays z w) :
    g z ≠ g w := by
  intro he
  have ht := hd.2
  rw [← he,Nat.lcm_self] at ht
  have hs := Nat.le_of_dvd (positive hz) ht
  have hi := Nat.gcd_le_right z.2 (Nat.zero_le x |>.trans_lt (ranges hz).1.1)
  change g z ≤ z.1 at hi
  obtain ⟨⟨_,h₁⟩,h₂,_⟩ := ranges hz
  omega

theorem two (hxy : x + k ≤ y) (hz : z ∈ board x y k) (hw : w ∈ board x y k)
    (hd : pays z w) (he : pays w z) (hn : z.2 ≠ w.2) : y < 2 * (k - 1) ^ 2 := by
  have h₁ : top z * top w ∣ z.2 := by
    rw [← second z]
    exact Nat.mul_dvd_mul_left _ (paid (positive hw) he)
  have h₂ : top z * top w ∣ w.2 := by
    rw [← second w,mul_comm]
    exact Nat.mul_dvd_mul_left _ (paid (positive hz) hd)
  have hs := short h₁ h₂ hn (ranges hz).2 (ranges hw).2
  by_contra! hh
  have ha := aligned hz hw (separation hxy hz hw (by
    rw [pow_two,← mul_assoc] at hh
    exact (Nat.mul_le_mul_left _ hs).trans hh))
  have h₃ := obtained (a := top z) (positive hz)
    (w := w) (by rw [second]; exact hd.2)
  have h₄ := obtained (a := top w) (positive hw)
    (w := z) (by rw [second]; exact he.2)
  rw [← ha,Nat.gcd_comm] at h₄
  have h₅ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive hz))
    (Nat.dvd_gcd h₄ h₃)
  have ht := le_of_mul_le_mul_right (h₅.trans_eq (one_mul _).symm)
    (Nat.gcd_pos_of_pos_left _ (positive hz))
  exact (not_lt_of_ge ht) (strict hxy hz)

end Erdos677.PayPair
