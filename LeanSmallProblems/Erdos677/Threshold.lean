module

public import LeanSmallProblems.Erdos677.Signal

/-!
# Erdős 677 用共同部分的大小将格子同余提升为等式

全矩阵的下界先约束两段乘积约分后的大小。再取任意部分格子的同余，
累积到显式阈值后就足以反推相等。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period
open scoped Nat

def total (m n k : ℕ) := Overlap.mass m n k (grid k)

def large (m n k : ℕ) :=
  prodI m k ≤ (k - 1)! * total m n k * Nat.lcmUpto k

theorem large_of_eq {m n k : ℕ} (hk : 0 < k) (he : lcmInterval m k = lcmInterval n k) :
    large m n k := by
  have h := prod_dvd_factorial_mul_lcmInterval' hk m
  rw [prod_Ioc_eq_prodI] at h
  have hf := full_mass m n k
  rw [← he,Nat.gcd_self] at hf
  unfold large total
  rw [mul_assoc,mul_comm (Overlap.mass _ _ _ _),hf]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _)) h

lemma scale_dvd {a k W : ℕ} (hk : 0 < k)
    (hd : Nat.lcmUpto k * W ∣ lcmInterval a k) : (k - 1)! * W ∣ prodI a k := by
  obtain ⟨t,ht,hl,he⟩ := Cross.scale hk a
  have hh : prodI a k * t = (k - 1)! * lcmInterval a k := by
    rw [he,prodI_eq_factorial_mul_choose,show k ! = k * (k - 1)! by
      simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1)]
    ring
  apply Nat.dvd_of_mul_dvd_mul_left ht
  rw [mul_comm t (prodI _ _),hh,mul_left_comm]
  exact Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_right hl _).trans hd)

theorem common_dvd (m n : ℕ) {k : ℕ} (hk : 0 < k) :
    (k - 1)! * total m n k ∣ (prodI m k).gcd (prodI n k) := by
  have hh := Nat.dvd_gcd_iff.mp (full_mass m n k).dvd
  exact Nat.dvd_gcd (scale_dvd hk hh.1) (scale_dvd hk hh.2)

theorem score_mod {m n k : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (A B : ℕ) :
    A * prodI m k ≡ B * prodI n k [MOD (k - 1)! * total m n k * score m n k S A B] := by
  let g := (prodI m k).gcd (prodI n k)
  let C := prodI n k / g
  let D := prodI m k / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hc : C.Coprime D := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hu : g * C = prodI n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : g * D = prodI m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : prodI m k * C = prodI n k * D := by rw [← hu,← hv]; ring
  have h : A * D ≡ B * C [MOD score m n k S A B] := by
    symm
    rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul,Int.natCast_dvd,score_eq hs hp hc]
    exact Nat.gcd_dvd_right _ _
  have hh := h.mul_left' g
  rw [mul_left_comm g,mul_left_comm g B,hv,hu] at hh
  exact hh.of_dvd (Nat.mul_dvd_mul_right (common_dvd m n hk) _)

theorem score_full {m n k A B : ℕ} {S : Finset (ℕ × ℕ)} (h : fits m n k S A B) :
    score m n k S A B = Overlap.mass m n k S := by
  apply prod_congr rfl
  intro z hz
  exact Nat.gcd_eq_left (Int.natCast_dvd.mp (h z hz).symm.dvd)

theorem lift_score {m n k A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m) (hab : A < B)
    (hh : B * prodI m k ≤ (k - 1)! * total m n k * score m n k S A B) :
    prodI m k * A = prodI n k * B := by
  have hp : prodI n k < prodI m k :=
    (prodI_le_pow n k).trans_lt ((Nat.pow_lt_pow_left (by omega : n + k < m + 1)
      hk.ne').trans_le (pow_le_prodI m k))
  have he := (score_mod hs hk A B).eq_of_lt_of_lt
    ((Nat.mul_lt_mul_of_pos_right hab (by omega)).trans_le hh)
    ((Nat.mul_lt_mul_of_pos_left hp (by omega)).trans_le hh)
  rwa [mul_comm A,mul_comm B] at he

theorem test {m n k : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m)
    (hw : Nat.lcmUpto k * coef m n k ≤ Overlap.mass m n k S) :
    lcmInterval m k = lcmInterval n k ↔
      large m n k ∧ coef n m k < coef m n k ∧ fits m n k S (coef n m k) (coef m n k) := by
  constructor
  · intro h
    exact ⟨large_of_eq hk h,strict hk hm h,whole hs ((exact_ratio m n k).mp h)⟩
  rintro ⟨hl,hab,hf⟩
  apply (exact_ratio m n k).mpr
  apply lift_score hs hk hm hab
  rw [score_full hf,mul_comm (coef m n k)]
  apply (Nat.mul_le_mul_right _ hl).trans
  rw [mul_assoc _ (Nat.lcmUpto k)]
  exact Nat.mul_le_mul_left _ hw

end Erdos677.Signal
