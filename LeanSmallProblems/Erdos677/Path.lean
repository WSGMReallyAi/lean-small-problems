module

public import LeanSmallProblems.Erdos677.WindowCarry

/-!
# 任意整数多项式给出的两段起点

比较最高次系数排除恒等式。所有正整数参数都必须整除同一个非零整数。
-/

@[expose] public section
namespace Erdos677.Path
open Polynomial Finset Period Erdos677.Height

theorem root_dvd {p : ℤ[X]} {t : ℕ} (ht : 0 < t) (he : p.eval (t : ℤ) = 0) :
    t ∣ p.trailingCoeff.natAbs := by
  let d := p.natTrailingDegree
  have h : (t : ℤ) ^ (d + 1) ∣ p.coeff d * (t : ℤ) ^ d := by
    apply dvd_term_of_isRoot_of_dvd_terms d (IsRoot.def.mpr he)
    intro j hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [coeff_eq_zero_of_lt_natTrailingDegree h,zero_mul]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
  rw [pow_succ,mul_comm (p.coeff d)] at h
  exact Int.natCast_dvd.mp ((mul_dvd_mul_iff_left (by positivity : (t : ℤ) ^ d ≠ 0)).mp h)

noncomputable def block (k : ℕ) (p : ℤ[X]) := ∏ i ∈ Ioc 0 k, (p + C (i : ℤ))

noncomputable def difference (k A B : ℕ) (p q : ℤ[X]) :=
  block k p * C (A : ℤ) - block k q * C (B : ℤ)

lemma top (k : ℕ) {p : ℤ[X]} (hp : 0 < p.natDegree) :
    (block k p).leadingCoeff = p.leadingCoeff ^ k := by
  rw [block,leadingCoeff_prod]
  have hh (i : ℕ) : (p + C (i : ℤ)).leadingCoeff = p.leadingCoeff :=
    leadingCoeff_add_of_degree_lt' (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hp))
  simp only [hh,prod_const,Nat.card_Ioc,Nat.sub_zero]

theorem nonzero {k A B : ℕ} {p q : ℤ[X]} (hk : 0 < k) (ha : 0 < A) (hab : A < B)
    (hc : A.Coprime B) (hd : B ∣ Nat.lcmUpto k)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) :
    difference k A B p q ≠ 0 := by
  intro h
  have h₁ := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp h)
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,top k hp,top k hq] at h₁
  have h₂ := congrArg Int.natAbs h₁
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h₂
  exact no_power hk ha hab hc hd
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)))
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq))) h₂

lemma value {m t : ℕ} {p : ℤ[X]} (he : p.eval (t : ℤ) = m) (k : ℕ) :
    (block k p).eval (t : ℤ) = prodI m k := by
  induction k with
  | zero => simp [block,prodI]
  | succ k ih =>
    have hi := Ioc_add_succ 0 k
    simp only [zero_add] at hi
    rw [block,hi,prod_insert (by simp),eval_mul,eval_add,eval_C,he,← block,ih,prodI]
    push_cast
    ring

theorem parameter {m n k t : ℕ} {p q : ℤ[X]} (hk : 0 < k) (hm : n + k ≤ m)
    (ht : 0 < t) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hx : p.eval (t : ℤ) = m) (hy : q.eval (t : ℤ) = n) (he : lcmInterval m k = lcmInterval n k) :
    let D := difference k (coef n m k) (coef m n k) p q
    0 < D.trailingCoeff.natAbs ∧ t ∣ D.trailingCoeff.natAbs := by
  intro D
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have hn : D ≠ 0 := nonzero hk (coef_pos n m k) (strict hk hm he) (Period.coprime n m k)
    (((dvd_mul_left _ _).trans hd).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) hp hq
  refine ⟨Int.natAbs_pos.mpr (trailingCoeff_ne_zero.mpr hn),root_dvd ht ?_⟩
  unfold D
  rw [difference,eval_sub,eval_mul,eval_mul,eval_C,eval_C,value hx,value hy,sub_eq_zero]
  exact_mod_cast (exact_ratio m n k).mp he

noncomputable def start (a i : ℕ) (p : ℤ[X]) := C (a : ℤ) * p - C (i : ℤ)

theorem margins {m n k t i j : ℕ} {p q : ℤ[X]} (hk : 0 < k) (hm : n + k ≤ m)
    (ht : 0 < t) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hx : p.eval (t : ℤ) = rows m n k i) (hy : q.eval (t : ℤ) = cols m n k j)
    (he : lcmInterval m k = lcmInterval n k) :
    let D := difference k (coef n m k) (coef m n k)
      (start (low m k i) i p) (start (low n k j) j q)
    0 < D.trailingCoeff.natAbs ∧ t ∣ D.trailingCoeff.natAbs := by
  have ha : 0 < low m k i := Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)
  have hb : 0 < low n k j := Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)
  apply parameter hk hm ht _ _ _ _ he
  · rwa [start,natDegree_sub_C,natDegree_C_mul (by positivity)]
  · rwa [start,natDegree_sub_C,natDegree_C_mul (by positivity)]
  · rw [start,eval_sub,eval_C,eval_mul,eval_C,hx,sub_eq_iff_eq_add]
    exact_mod_cast (edges he hi).1.symm
  · rw [start,eval_sub,eval_C,eval_mul,eval_C,hy,sub_eq_iff_eq_add]
    exact_mod_cast (edges he hj).2.symm

end Erdos677.Path
