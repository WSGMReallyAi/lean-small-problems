module

public import LeanSmallProblems.Erdos677.RayModJoin

/-!
# 联合模数与贝祖根的精确公因子

约化后的贝祖系数和偏移矩在整个联合模数上都是单位。带符号斜率在基础模数
上也是单位，因此所有公因子都来自额外的 D²，且对应素数在联合模数中恰为二次。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k g m n p q D N K H l : ℕ} {γ : ℤ}

/-- 允许 D 与基础模数有公共素因子。 -/
theorem pairRoot_profile (hn : 0 < N) (hd : D.Coprime K) (hh : D.Coprime H)
    (hv : K.gcd N = H.gcd N) (hγ : IsCoprime (N : ℤ) γ) :
    (reducedMod N K * D ^ 2).gcd (pairRoot N K H D γ).natAbs = (D ^ 2).gcd γ.natAbs ∧
      (reducedMod N K).Coprime (pairRoot N K H D γ).natAbs := by
  let δ := K.gcd N
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right _ hn
  have ha : IsCoprime (K.gcdA (N * D ^ 2)) (↑(reducedMod N K * D ^ 2) : ℤ) := by
    have hg : K.gcd (N * D ^ 2) = δ := by
      rw [Nat.gcd_comm, (hd.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
    refine ⟨↑(K / δ), K.gcdB (N * D ^ 2), ?_⟩
    apply mul_left_cancel₀ (show (δ : ℤ) ≠ 0 by positivity)
    have h₁ : δ * reducedMod N K = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h₂ : δ * (K / δ) = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [mul_add, ← mul_assoc, mul_comm (K.gcdB _), ← mul_assoc (δ : ℤ),
      ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, h₁, h₂, mul_one, ← Nat.gcd_eq_gcd_ab, hg]
  have hb : (H / δ).Coprime (reducedMod N K * D ^ 2) := by
    apply Nat.Coprime.mul_right
    · unfold reducedMod
      rw [show δ = H.gcd N from hv, hv]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hn)
    · exact (hh.symm.pow_right 2).of_dvd_left
        (Nat.div_dvd_of_dvd (hv.dvd.trans (Nat.gcd_dvd_left _ _)))
  have hc := Int.isCoprime_iff_nat_coprime.mp ha
  have he := Int.isCoprime_iff_nat_coprime.mp hγ
  rw [Int.natAbs_natCast] at hc he
  have hf : (reducedMod N K).Coprime γ.natAbs :=
    he.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right K N))
  rw [pairRoot, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
  constructor
  · rw [Nat.gcd_comm, (hc.mul_left hb).gcd_mul_left_cancel, Nat.gcd_comm, hf.gcd_mul_left_cancel]
  · exact ((hc.mul_left hb).symm.of_dvd_left (dvd_mul_right _ _)).mul_right hf

/-- 对任意可用的 D，公共部分精确等于 D² 与带符号斜率的最大公因数。 -/
theorem jointRoot_profile (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    (jointMod k A B p q D).gcd (jointRoot k A B p q D).natAbs =
      (D ^ 2).gcd (signedSlope k A B p q).natAbs ∧
    (reducedMod (sqScale (spanCap k A B p q) k) (jointCoeff k A B p q)).Coprime
      (jointRoot k A B p q D).natAbs := by
  intro A B
  let G := spanCap k A B p q
  let J := strippedDiff k A B p q
  let E := strippedSlope k A B p q
  have hG : 0 < G :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  have hv : J.gcd (sqScale G k ^ 2) = sqScale G k * (offsetMoment k).gcd (sqScale G k) :=
    (unitCap_spec (I := A * B) (by omega : 2 ≤ k) (spanBudget_dvd k A B p q)
      (stripped_pos hk hm he hx hy)).1.1.2
  apply pairRoot_profile (pow_pos (reducedScale_pos _ hG) _) hd.2.1
    (moment_coprime (by omega) hd.1) (coeff_profile hG hv)
  have hj : sqScale G k ∣ J := (dvd_mul_right _ _).trans (hv.symm.dvd.trans (Nat.gcd_dvd_left _ _))
  have h₀ : 0 < residual k A B p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm he hx hy (by omega))
  have hc : J.Coprime E := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₀)
  apply IsCoprime.of_isCoprime_of_dvd_left _ (Int.natCast_dvd_natCast.mpr hj)
  obtain ⟨a,b,h⟩ := hc.isCoprime
  refine ⟨a + b * (q : ℤ) ^ 2, -b, ?_⟩
  change _ * (J : ℤ) + -b * ((J : ℤ) * (q : ℤ) ^ 2 - E) = 1
  linear_combination h

/-- 根的任意素因子在联合模数中的次数完全由 D 决定。 -/
theorem jointRoot_valuation (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) (hl : l.Prime)
    (hr : (l : ℤ) ∣ jointRoot k (coef n m k) (coef m n k) p q D) :
    (jointMod k (coef n m k) (coef m n k) p q D).factorization l = 2 * D.factorization l := by
  let A := coef n m k
  let B := coef m n k
  let M := reducedMod (sqScale (spanCap k A B p q) k) (jointCoeff k A B p q)
  have hc := (jointRoot_profile hk hm he hx hy hd).2
  have hn : ¬ l ∣ M :=
    fun h ↦ hl.not_dvd_one ((Nat.dvd_gcd h (Int.natCast_dvd.mp hr)).trans hc.gcd_eq_one.dvd)
  have hM : M ≠ 0 := fun h ↦ hn (h ▸ dvd_zero l)
  change (M * D ^ 2).factorization l = _
  rw [Nat.factorization_mul hM (pow_ne_zero 2 hd.1.1.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, zero_add, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

/-- 即使不预先假设 l 整除联合模数，也能排除其三次幂。 -/
theorem jointRoot_thin (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) (hl : l.Prime)
    (hr : (l : ℤ) ∣ jointRoot k (coef n m k) (coef m n k) p q D) :
    ¬ l ^ 3 ∣ jointMod k (coef n m k) (coef m n k) p q D := by
  have hG : 0 < spanCap k (coef n m k) (coef m n k) p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  rw [hl.pow_dvd_iff_le_factorization (jointMod_pos hG hd.1).ne',
    jointRoot_valuation hk hm he hx hy hd hl hr]
  have := hd.1.1.natFactorization_le_one l
  omega

end Erdos677.Ray
