module

public import LeanSmallProblems.Erdos677.Range

/-!
# 同一尺度上行列乘积的整数障碍

若各行和各列在共同尺度下的首项为正整数，且这两组首项的乘积相等，
则至少有一行或一列必须有足够大的余项。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Period MatrixLaw

variable {m n k Z : ℕ}

theorem no_power {A B x y : ℕ} (hk : 0 < k) (ha : 0 < A) (hab : A < B)
    (hc : A.Coprime B) (hd : B ∣ Nat.lcmUpto k) (hx : 0 < x) (hy : 0 < y) :
    x ^ k * A ≠ y ^ k * B := by
  intro he
  obtain ⟨p,hp,hpB⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  have hb := ha.trans hab
  have h₁ := hp.factorization_pos_of_dvd hb.ne' hpB
  have h₂ := (Nat.factorization_le_iff_dvd hb.ne' (Nat.lcmUpto_pos k).ne').mpr hd p
  rw [Nat.factorization_lcmUpto k hp] at h₂
  have h₃ := h₂.trans_lt (Nat.log_lt_self p hk.ne')
  have h₄ : ¬p ∣ A := fun h ↦ hp.ne_one ((hc.coprime_dvd_left h).eq_one_of_dvd hpB)
  have hh := congrArg (fun t : ℕ ↦ t.factorization p) he
  simp only [Nat.factorization_mul (pow_pos hx k).ne' ha.ne',
    Nat.factorization_mul (pow_pos hy k).ne' hb.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd h₄,add_zero] at hh
  have ht : y.factorization p < x.factorization p := by
    by_contra! h
    have := Nat.mul_le_mul_left k h
    omega
  have hv := Nat.mul_le_mul_left k (show y.factorization p + 1 ≤ x.factorization p from ht)
  rw [mul_add,mul_one] at hv
  omega

def rows (m n k i : ℕ) := ∏ j ∈ Ioc 0 k, packet m n k (i,j)
def cols (m n k j : ℕ) := ∏ i ∈ Ioc 0 k, packet m n k (i,j)

theorem edges (he : lcmInterval m k = lcmInterval n k) {i : ℕ} (hi : i ∈ Ioc 0 k) :
    m + i = (m + i).gcd (Nat.lcmUpto k) * rows m n k i ∧
    n + i = (n + i).gcd (Nat.lcmUpto k) * cols m n k i := by
  constructor
  · have h := (split_prod (singleton_subset_iff.mpr hi) (Subset.refl (Ioc 0 k)) he).1
    simpa [small,Overlap.mass,prod_product,rows] using h
  · have h := (split_prod (Subset.refl (Ioc 0 k)) (singleton_subset_iff.mpr hi) he).2
    simpa [small,Overlap.mass,prod_product,cols] using h

theorem low_ratio (he : lcmInterval m k = lcmInterval n k) :
    small m k (Ioc 0 k) * coef n m k = small n k (Ioc 0 k) * coef m n k := by
  have ht := (exact_ratio m n k).mp he
  obtain ⟨ha,hb⟩ := split_prod (Subset.refl (Ioc 0 k)) (Subset.refl (Ioc 0 k)) he
  have eqP (a t : ℕ) : (∏ i ∈ Ioc 0 t, (a + i)) = prodI a t := by
    induction t with
    | zero => simp [prodI]
    | succ t ih =>
      have hi := Ioc_add_succ 0 t
      simp only [zero_add] at hi
      rw [hi,prod_insert (by simp),ih,prodI,add_assoc]
  simp only [eqP,Overlap.mass,sdiff_self,bot_eq_empty,prod_empty,mul_one] at ha hb
  rw [ha,hb,mul_right_comm,mul_right_comm (small n k _)] at ht
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun _ hz ↦ packet_pos m n k hz) ht

/-- 误差在乘低层因子后仍不足以跨过下一个尺度边界。 -/
def close (k Z r u : ℕ) := Z * r ≤ u ∧ Nat.lcmUpto k * (u - Z * r) + k ≤ Z

lemma extract {a i r u : ℕ} (hi : i ∈ Ioc 0 k)
    (ha : a + i = (a + i).gcd (Nat.lcmUpto k) * u) (h : close k Z r u) :
    (a + i).gcd (Nat.lcmUpto k) * r = (a + k) / Z := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  obtain ⟨hu,ht⟩ := h
  let g := (a + i).gcd (Nat.lcmUpto k)
  have hg : g ≤ Nat.lcmUpto k := Nat.gcd_le_right _ (Nat.lcmUpto_pos k)
  have he : a + i = g * r * Z + g * (u - Z * r) := by
    rw [show g * r * Z = g * (Z * r) by ring,← mul_add,Nat.add_sub_of_le hu]
    exact ha
  have hh' := Nat.mul_le_mul_right (u - Z * r) hg
  symm
  exact Nat.div_eq_of_lt_le (by change g * r * Z ≤ _; omega)
    (by change _ < (g * r + 1) * Z; rw [add_mul,one_mul]; omega)

theorem leading {r s : ℕ → ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (hprod : (∏ i ∈ Ioc 0 k, r i) = ∏ j ∈ Ioc 0 k, s j)
    (hr : ∀ i ∈ Ioc 0 k, 0 < r i ∧ close k Z (r i) (rows m n k i))
    (hs : ∀ j ∈ Ioc 0 k, 0 < s j ∧ close k Z (s j) (cols m n k j)) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hx (i) (hi : i ∈ Ioc 0 k) := extract hi (edges he hi).1 (hr i hi).2
  have hy (i) (hi : i ∈ Ioc 0 k) := extract hi (edges he hi).2 (hs i hi).2
  have ho : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide,hk⟩
  have hp : 0 < (m + k) / Z := (hx 1 ho) ▸
    Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)) (hr 1 ho).1
  have hq : 0 < (n + k) / Z := (hy 1 ho) ▸
    Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)) (hs 1 ho).1
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  apply no_power hk (coef_pos n m k) (strict hk hm he) (Period.coprime n m k)
    (((dvd_mul_left _ _).trans hd).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) hp hq
  have h₁ := prod_congr (s₁ := Ioc 0 k) rfl hx
  have h₂ := prod_congr (s₁ := Ioc 0 k) rfl hy
  simp only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero] at h₁ h₂
  rw [← h₁,← h₂,hprod,mul_right_comm,mul_right_comm (∏ i ∈ Ioc 0 k,
    (n + i).gcd (Nat.lcmUpto k))]
  exact congrArg (· * ∏ j ∈ Ioc 0 k, s j) (low_ratio he)

end Erdos677.Height
