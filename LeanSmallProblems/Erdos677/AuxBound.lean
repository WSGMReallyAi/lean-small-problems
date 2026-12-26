module

public import LeanSmallProblems.Erdos677.Universal

/-!
# 一对辅助系数在所有尺度和窗口的统一高度估计

绝对值上界不需要假设两个最小公倍数不相等。剩下的条件是行列式非零。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Signal Readout Deficit Period Erdos677.Height
open scoped Nat

variable {m n k C D c : ℕ}

def delta (m n k C D : ℕ) := (det C D (coef n m k) (coef m n k)).natAbs

theorem factor (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    (prodI m k).gcd (prodI n k) * D = prodI m k ∧
    (prodI m k).gcd (prodI n k) * C = prodI n k := by
  obtain ⟨t,hm,hn⟩ := ray hp hc (show prodI m k * prodI n k = prodI n k * prodI m k from
    mul_comm _ _)
  rw [hn,hm,Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem zero_iff (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    delta m n k C D = 0 ↔ lcmInterval m k = lcmInterval n k := by
  have hg : 0 < (prodI m k).gcd (prodI n k) := Nat.gcd_pos_of_pos_left _
    (by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  obtain ⟨hu,hv⟩ := factor hp hc
  rw [delta,Int.natAbs_eq_zero,det,sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul,
    Nat.cast_inj,exact_ratio,← mul_right_inj' hg.ne',← mul_assoc,← mul_assoc,hv,hu]
  exact eq_comm

theorem basic (hk : 0 < k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    (k - 1)! * Signal.total m n k * delta m n k C D ≤ 4 ^ k * prodI m k := by
  obtain ⟨hu,hv⟩ := factor hp hc
  let G := (prodI m k).gcd (prodI n k)
  have hs := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have ha : coef n m k ≤ 4^k := (Nat.le_of_dvd (Nat.lcmUpto_pos k)
    (((dvd_mul_right _ _).trans hs).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))).trans (lcmUpto_le_four_pow k)
  have hb := (coef_le hk hm).trans (lcmUpto_le_four_pow k)
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hn := (prodI_le_pow n k).trans ((Nat.pow_le_pow_left
    (by omega : n+k ≤ m+1) _).trans (pow_le_prodI m k))
  apply (Nat.mul_le_mul_right _ (Nat.le_of_dvd hg (common_dvd m n hk))).trans
  have he : G * delta m n k C D =
      ((↑(coef m n k * prodI n k) : ℤ) - ↑(coef n m k * prodI m k)).natAbs := by
    rw [delta,← Int.natAbs_natCast G,← Int.natAbs_mul,det,
      show coef m n k * prodI n k = G * (C * coef m n k) by
        rw [← mul_assoc,hv,mul_comm],
      show coef n m k * prodI m k = G * (D * coef n m k) by
        rw [← mul_assoc,hu,mul_comm]]
    push_cast
    ring_nf
  rw [he]
  have h₁ := Nat.mul_le_mul hb hn
  have h₂ := Nat.mul_le_mul_right (prodI m k) ha
  omega

theorem mass_strict (hk : 0 < k)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k)) :
    (2 * (m + 1)) ^ k < (3 * k) ^ k * Signal.total m n k := by
  have hw : 0 < Signal.total m n k := prod_pos fun _ hz ↦ packet_pos _ _ _ hz
  rw [mul_pow]
  apply (Nat.mul_le_mul_left (2^k) hb).trans_lt
  rw [limit,mul_right_comm (k-1)!,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (scaled_lt hk) hw

theorem weak_bound (hk : 0 < k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (ht : 24 * c * k * (m + k) ≤ (m + 1) ^ 2) :
    c ^ k * delta m n k C D < Signal.total m n k := by
  let R := delta m n k C D
  have hh : R * (m+1)^k ≤ (16*(m+k))^k := by
    calc
      _ ≤ R * limit k (Signal.total m n k) := Nat.mul_le_mul_left _ hb
      _ = (k-1)! * Signal.total m n k * R * Nat.lcmUpto k := by unfold limit; ring
      _ ≤ 4^k * (m+k)^k * 4^k := Nat.mul_le_mul
        ((basic hk hm hp hc).trans (Nat.mul_le_mul_left _ (prodI_le_pow m k)))
        (lcmUpto_le_four_pow k)
      _ = _ := by simp only [← mul_pow]; ring
  apply Nat.lt_of_mul_lt_mul_right (a := (m+1)^k)
  apply Nat.lt_of_mul_lt_mul_left (a := (3*k)^k)
  calc
    _ = (3*k)^k * c^k * (R * (m+1)^k) := by unfold R; ring
    _ ≤ (3*k)^k * c^k * (16*(m+k))^k := Nat.mul_le_mul_left _ hh
    _ ≤ (2*(m+1))^k * (m+1)^k := by
      simp only [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    _ < _ := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (mass_strict hk hb) (by positivity)

/-- 强高度条件直接给出略小的线性门槛。 -/
theorem strong_bound (hk : 0 < k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (hl : large m n k) (ht : 24 * c * k ≤ m + 1) :
    c ^ k * delta m n k C D < Signal.total m n k := by
  have hh : delta m n k C D ≤ 16^k := by
    have hw : 0 < Signal.total m n k := prod_pos fun _ hz ↦ packet_pos _ _ _ hz
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos (k-1)) hw)
    apply (basic hk hm hp hc).trans
    apply (Nat.mul_le_mul_left _ hl).trans
    rw [mul_left_comm]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow k)).trans
    rw [← mul_pow]
    exact le_rfl
  apply (Nat.mul_le_mul_left (c^k) hh).trans_lt
  rw [← mul_pow]
  exact floor_mass hk ((pow_le_prodI m k).trans hl) (by nlinarith)

def certificate (m n k C D : ℕ) (S : Finset (ℕ × ℕ)) :=
  universal m n k C D ∧ fits m n k S C D ∧
    0 < price m n k (coef n m k) (coef m n k) S C D ∧
    price m n k (coef n m k) (coef m n k) S C D < Overlap.mass m n k S

/-- 同一对系数在所有允许删法上同时有效。 -/
theorem robust {T : ℕ} (hm : n + k < m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (ht : T * delta m n k C D < Signal.total m n k)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) (hd : Overlap.mass m n k (grid k \ S) ≤ T) :
    certificate m n k C D S ↔ lcmInterval m k ≠ lcmInterval n k := by
  have hf := whole hs hp
  have he : price m n k (coef n m k) (coef m n k) S C D = delta m n k C D := by
    rw [price,(one_iff hs).mpr hf,one_mul]; rfl
  rw [certificate,he,ne_eq,← zero_iff hp hc]
  constructor
  · exact fun h ↦ h.2.2.1.ne'
  intro h
  refine ⟨(universal_iff hm).mpr hp,hf,Nat.pos_of_ne_zero h,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := Overlap.mass m n k (grid k \ S))
  rw [Overlap.mass,Overlap.mass,prod_sdiff hs]
  exact (Nat.mul_le_mul_right _ hd).trans_lt ht

/-- 在弱高度区间内，不需要两段不同的假设。任一尺度或窗口不通过即可构造。 -/
theorem trigger (hk : 0 < k) (hm : n + k < m)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (ht : (24 * c + 1) * k ≤ m + 1)
    {p : Query} (hv : p.valid k) (hn : ¬ (p.read m n k).ok (coef n m k) (coef m n k)) :
    ∃ C D, C.Coprime D ∧ ∀ S ⊆ grid k, Overlap.mass m n k (grid k \ S) ≤ c ^ k →
      certificate m n k C D S := by
  obtain ⟨C,D,hp,hc⟩ := reduced m n k
  have hu : 24*c*k*(m+k) ≤ (m+1)^2 := by
    nlinarith [Nat.mul_le_mul_right (m+k) ht,Nat.mul_le_mul_left k ht]
  have hh := weak_bound hk hm.le hp hc hb hu
  refine ⟨C,D,hc,fun _ hs hd ↦ (robust hm hp hc hh hs hd).mpr ?_⟩
  exact fun he ↦ hn (Query.sound hm hv ((exact_ratio m n k).mp he)).2

end Erdos677.Auxiliary
