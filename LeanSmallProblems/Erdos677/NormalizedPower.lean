module

public import LeanSmallProblems.Erdos677.PoleUniform
public import Mathlib.RingTheory.Polynomial.Content

/-!
# 逐项公因数归一化、任意幂整除和固定长度下的整数比较
-/

@[expose] public section
open Finset
open Erdos677 Erdos677.Packets Erdos677.PolePrice
namespace Erdos677.NormalizedPower
noncomputable section

/-- 若截断后的整数展开和真整除多给一层，则首项真为零。
    U 的幂只需与 q 的公因数有界，不要求 U 为单位。 -/
theorem leading_vanishes {q u j C : ℕ} {a V t : ℤ}
    (hq : 0 < q) (expand : V = (q : ℤ) ^ j * (a * (u : ℤ) ^ j + q * t))
    (dv : (q : ℤ) ^ (j + 1) ∣ V)
    (cg : Nat.gcd q (u ^ j) ≤ C) (small : C * a.natAbs < q) : a = 0 := by
  rw [expand, pow_succ] at dv
  have hn : (q : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
  have dh := (mul_dvd_mul_iff_left hn).mp dv
  have da : (q : ℤ) ∣ a * (u : ℤ) ^ j :=
    (dvd_add_left (dvd_mul_right (q : ℤ) t)).mp dh
  have dn := Int.natAbs_dvd_natAbs.mpr da
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at dn
  have dg : q ∣ a.natAbs * Nat.gcd q (u ^ j) := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) dn
  by_contra h
  have hp := Nat.gcd_pos_of_pos_left (u ^ j) hq
  have hb := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr h) hp) dg
  exact small.not_ge (hb.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ cg))

/-- 对所有依输入而选的非空权表，同时控制真实格积。
    m 是晚起点，非负整权表以晚段为第一坐标。 -/
theorem upper_mass {k a b : ℕ} (hk : 0 < k) (hab : b < k * a) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ w : ℕ × ℕ → ℕ, 0 < ∑ z ∈ grid k, w z →
      weight m n k w ^ b < m ^ (a * ∑ z ∈ grid k, w z) := by
  obtain ⟨H,hH⟩ := PoleUniform.all_upper hk hab
  refine ⟨H,fun m n hm he hh w hw => ?_⟩
  have h := PoleUniform.multiply (fun z hz => pow_pos (packet_pos m n k hz) b)
    (hH m n hm he hh) hw
  simp_rw [show ∀ z, (packet m n k z ^ b) ^ w z = (packet m n k z ^ w z) ^ b
    from fun z => by rw [← pow_mul, ← pow_mul, mul_comm b]] at h
  rw [prod_pow, prod_pow_eq_pow_sum, ← pow_mul] at h
  exact h

/-- 余量的有限尺度检验。T 包含代数范数和实处误差造成的损失。 -/
theorem gap {b m D a s M V T L : ℕ}
    (ht : 0 < T) (hl : 0 < L) (hM : M ^ b < m ^ (a * s)) (hV : m ^ D ≤ V * T)
    (budget : m ^ (a * s) * (L * T) ^ b ≤ m ^ (D * b)) : M * L < V := by
  have h := Nat.mul_lt_mul_of_pos_right hM (pow_pos (Nat.mul_pos hl ht) b)
  have hc := Nat.pow_le_pow_left hV b
  rw [← pow_mul] at hc
  have hd := (h.trans_le budget).trans_le hc
  rw [← mul_pow, ← mul_assoc] at hd
  exact lt_of_not_ge fun hv => hd.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_right T hv) b)

/-- 单次选阈值，之后可按实际起点选择整表、次数、损失与欲证倍数。
    W 是实际使用的模数，C 用于比较不同的格包约定。 -/
theorem simultaneous_gap {k a b : ℕ} (hk : 0 < k) (hab : b < k * a) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ (w : ℕ × ℕ → ℕ) (D T C L V W : ℕ),
      0 < ∑ z ∈ grid k, w z → 0 < T → 0 < C → 0 < L →
      W ≤ weight m n k w * C → m ^ D ≤ V * T →
      m ^ (a * ∑ z ∈ grid k, w z) * (C * L * T) ^ b ≤ m ^ (D * b) →
      W * L < V := by
  obtain ⟨H,hH⟩ := upper_mass hk hab
  refine ⟨H,fun m n hm he hh w D T C L V W hw ht hc hl hW hV budget => ?_⟩
  have hv := gap ht (Nat.mul_pos hc hl) (hH m n hm he hh w hw) hV budget
  rw [← mul_assoc] at hv
  exact (Nat.mul_le_mul_right L hW).trans_lt hv

open Polynomial

/-- 缩放第 i 项的系数。 -/
theorem scale_coeff (V : ℤ[X]) (a : ℤ) (i : ℕ) :
    (V.comp (C a * X)).coeff i = V.coeff i * a ^ i := by
  induction V using Polynomial.induction_on' with
  | add p q h g => rw [add_comp, coeff_add, h, g, coeff_add, add_mul]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      mul_pow, ← mul_assoc, ← C_pow, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

/-- 把所有行根提供的整数内容上界并成一份。
    V i 在第 i 个根处取值，r i 是共同步长除以对应因子。
    使用这些幂的一个 Bézout 关系。 -/
theorem root_content {ι : Type*} (s : Finset ι) (V : ι → ℤ[X]) (r w : ι → ℤ)
    (R : ℤ[X]) (L : ℤ) (n : ℕ)
    (hR : ∀ i ∈ s, R = (V i).comp (C (r i) * X))
    (hd : ∀ i ∈ s, (V i).natDegree ≤ n)
    (he : ∀ i ∈ s, (V i).eval (-1) ∣ L)
    (hb : ∑ i ∈ s, w i * r i ^ n = 1) : R.content ∣ L := by
  have h : ∀ i ∈ s, R.content ∣ r i ^ n * L := by
    intro i hi
    refine dvd_trans ?_ (mul_dvd_mul_left (r i ^ n) (he i hi))
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.dvd_sum fun j hj => ?_
    have hjn : j ≤ n := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (hd i hi)
    have ha : R.content ∣ R.coeff j := content_dvd_coeff _
    rw [hR i hi, scale_coeff] at ha
    rw [hR i hi, mul_left_comm]
    exact ha.trans (mul_dvd_mul_left _ (dvd_mul_of_dvd_left (pow_dvd_pow _ hjn) _))
  conv_rhs => rw [← one_mul L, ← hb, Finset.sum_mul]
  exact Finset.dvd_sum fun i hi => by rw [mul_assoc]; exact dvd_mul_of_dvd_right (h i hi) _

/-- 在同一变量中提出任意幂后，再除去所有项的公因数。
    G 预先取为 F(z·X)，U(0)=1。R 是换元后的强制因子。
    只需控制 R 的内容。 -/
theorem preserve_power {G U R : ℤ[X]} {e : ℕ} {L : ℤ}
    (hg : G ≠ 0) (hu : U.eval 0 = 1) (hr : R ^ e ∣ G.comp U)
    (hl : R.content ∣ L) :
    R.eval 0 ^ e ∣ L ^ e * G.primPart.eval 1 := by
  obtain ⟨Q, hQ⟩ := hr
  have hpow : (R ^ e).content = R.content ^ e := by
    clear hQ
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, content_mul, ih, pow_succ]
  have hd : G.content ∣ R.content ^ e * Q.content := by
    rw [← hpow, ← content_mul, ← hQ, dvd_content_iff_C_dvd]
    exact ⟨G.primPart.comp U, by
      conv_lhs => rw [G.eq_C_content_mul_primPart, mul_comp, C_comp]⟩
  have hval := congrArg (Polynomial.eval (0 : ℤ)) hQ
  simp only [eval_comp, hu, eval_mul, eval_pow] at hval
  have he : G.eval 1 = G.content * G.primPart.eval 1 := by
    conv_lhs => rw [G.eq_C_content_mul_primPart, eval_mul, eval_C]
  have hqe : Q.content ∣ Q.eval 0 := by
    simpa only [eval_C] using
      (eval_dvd (x := (0 : ℤ)) (dvd_content_iff_C_dvd.mp (dvd_refl Q.content)))
  have hn : G.content ≠ 0 := by simpa only [ne_eq, content_eq_zero_iff] using hg
  apply (mul_dvd_mul_iff_left hn).mp
  rw [mul_left_comm G.content, ← he, hval, mul_left_comm (L ^ e), mul_comm G.content]
  exact mul_dvd_mul_left _ (hd.trans (mul_dvd_mul (pow_dvd_pow_of_dvd hl _) hqe))

/-- 对一个输入把变量、各根、任意重数与内容归一化联合起来。
    展开与 Bézout 证书可依赖该点，不要求预先指定统一周期。 -/
theorem normalized_divisibility {ι : Type*} (s : Finset ι)
    (F P D A U : ℤ[X]) (V : ι → ℤ[X]) (r w : ι → ℤ)
    (z L : ℤ) (e n : ℕ)
    (hF : F.comp (C z * X) ≠ 0)
    (hdv : D ^ e ∣ F.comp P)
    (ha : P.comp A = C z * U)
    (hu : U.eval 0 = 1)
    (hR : ∀ i ∈ s, D.comp A = (V i).comp (C (r i) * X))
    (hd : ∀ i ∈ s, (V i).natDegree ≤ n)
    (he : ∀ i ∈ s, (V i).eval (-1) ∣ L)
    (hb : ∑ i ∈ s, w i * r i ^ n = 1) :
    (D.eval (A.eval 0)) ^ e ∣ L ^ e * (F.comp (C z * X)).primPart.eval 1 := by
  rw [← eval_comp]
  apply preserve_power hF hu _ (root_content s V r w _ L n hR hd he hb)
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← ha, ← comp_assoc]
  obtain ⟨Q,hQ⟩ := hdv
  rw [hQ, mul_comp, pow_comp]
  exact dvd_mul_right _ _

end
end Erdos677.NormalizedPower
