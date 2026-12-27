module

public import LeanSmallProblems.Erdos677.RaySquare
public import LeanSmallProblems.Erdos677.WindowValuation

/-!
# 正反方向的高层命中与短余段

把已有的窗口商精确等式用于长度以上的整层。固定方向后无需猜测
区间最小公倍数的指数。两侧指数相等时可直接压低中心尺度上界。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap WindowValuation

variable {m n k p q g l e D R C : ℕ}

/-- 素数幂 Q 命中区间，当且仅当起点余数加上长度至少达到 Q。 -/
theorem carry_iff (hl : l.Prime) (he : 0 < e) :
    l ^ e ∣ lcmInterval n k ↔ l ^ e ≤ n % (l ^ e) + k := by
  have hq := pow_pos hl.pos e
  have ht := Nat.mod_add_div n (l ^ e)
  constructor
  · intro hd
    obtain ⟨x,hx,hx'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hl he hd
    rw [mem_Ioc] at hx
    have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt ((Nat.mul_div_le n (l ^ e)).trans_lt hx.1))
      (Nat.dvd_sub hx' (dvd_mul_right _ _))
    omega
  · intro hh
    have hs := Nat.mod_lt n hq
    exact (dvd_add (dvd_mul_right (l ^ e) (n / l ^ e)) (dvd_refl _)).trans
      (dvd_lcmInterval (by omega) (by omega))

/-- 对任意满足窗口商等式的正步长 D 和系数差 C，若 Q ≥ k 且 Q ∣ D，
命中与否恰由 D、C 的指数决定。 -/
theorem window_carry (hk : 2 ≤ k) (hl : l.Prime) (hkq : k ≤ l ^ e)
    (hd : 0 < D) (hc : 0 < C) (hq : l ^ e ∣ D)
    (hw : C.gcd (D / D.gcd (Nat.lcmUpto (k - 1))) = D / D.gcd (lcmInterval n k)) :
    l ^ e ≤ n % (l ^ e) + k ↔ e + C.factorization l ≤ D.factorization l := by
  have hs := (Nat.log_lt_iff_lt_pow hl.one_lt (show k-1 ≠ 0 by omega)).mpr
    (by omega : k-1 < l ^ e)
  rw [← carry_iff hl (by omega : 0 < e), hl.pow_dvd_iff_le_factorization
    (lcmInterval_pos n k).ne']
  rw [hl.pow_dvd_iff_le_factorization hd.ne'] at hq
  have hp : 0 < D / D.gcd (Nat.lcmUpto (k - 1)) :=
    Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  have hh := congrArg (fun z ↦ Nat.factorization z l) hw
  rw [Nat.factorization_gcd hc.ne' hp.ne', Finsupp.inf_apply,
    Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply, Finsupp.tsub_apply,
    Nat.factorization_gcd hd.ne' (Nat.lcmUpto_pos _).ne',
    Nat.factorization_gcd hd.ne' (lcmInterval_pos _ _).ne',
    Finsupp.inf_apply, Finsupp.inf_apply, Nat.factorization_lcmUpto _ hl] at hh
  omega

/-- 消去因子 2 后，将命中与中心尺度的一个线性指数不等式等价起来。 -/
theorem scale_carry (hk : 2 ≤ k) (hl : l.Prime) (ho : l ≠ 2)
    (hkq : k ≤ l ^ e) (hd : 0 < D) (hc : 0 < C) (hs : R * g = 2 * D)
    (hw : C.gcd (D / D.gcd (Nat.lcmUpto (k - 1))) = D / D.gcd (lcmInterval n k))
    (hq : e ≤ R.factorization l + g.factorization l) :
    l ^ e ≤ n % (l ^ e) + k ↔
      e + C.factorization l ≤ R.factorization l + g.factorization l := by
  have ht : 0 < R * g := hs.symm ▸ (by omega : 0 < 2 * D)
  have hf := congrArg (fun z ↦ Nat.factorization z l) hs
  rw [Nat.factorization_mul (Nat.pos_of_mul_pos_right ht).ne' (Nat.pos_of_mul_pos_left ht).ne',
    Nat.factorization_mul (by decide : 2 ≠ 0) hd.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm ho), zero_add] at hf
  rw [hf] at hq ⊢
  exact window_carry hk hl hkq hd hc ((hl.pow_dvd_iff_le_factorization hd.ne').mpr hq) hw

/-- 在平移、反射两方向上统一的高层命中公式。 -/
theorem direction_carry (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (heq : lcmInterval m k = lcmInterval n k)
    (hl : l.Prime) (ho : l ≠ 2) (hkq : k ≤ l ^ e)
    (hr : (R = p - q ∧ C = signedGap (coef n m k) (coef m n k) 1 k) ∨
      (R = p + q ∧ C = signedGap (coef n m k) (coef m n k) (-1) k))
    (hR : e ≤ R.factorization l + g.factorization l) :
    l ^ e ≤ n % (l ^ e) + k ↔
      e + C.factorization l ≤ R.factorization l + g.factorization l := by
  have hab := strict (by omega : 0 < k) hm heq
  have hc (s : ℤ) (hs : s = 1 ∨ s = -1) :
      0 < signedGap (coef n m k) (coef m n k) s k := by
    unfold signedGap
    rcases hs with rfl|rfl
    · rw [one_pow, one_mul]; omega
    · rcases neg_one_pow_eq_or ℤ k with ht|ht <;> rw [ht] <;> simp only [one_mul,neg_mul] <;> omega
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact scale_carry hk hl ho hkq (by omega : 0 < m - n)
      (hc 1 (Or.inl rfl)) (by rw [Nat.sub_mul, ← hx, ← hy]; unfold center; omega)
      (WindowValuation.forward (by omega) heq) hR
  · exact scale_carry hk hl ho hkq (by omega : 0 < m + n + k + 1)
      (hc (-1) (Or.inr rfl)) (by rw [Nat.add_mul, ← hx, ← hy]; unfold center; omega)
      (WindowValuation.reverse heq) hR

private theorem rem_center {Q : ℕ} (hk : Even k) (ho : Odd Q)
    (hkq : k ≤ Q) (hy : center n k = q * g) :
    Q ∣ q * g ↔ 2 * (n % Q) + k + 1 = Q := by
  have hh := Nat.odd_iff.mp ho
  have ht := Nat.even_iff.mp hk
  have hq : 0 < Q := by omega
  have hr := Nat.mod_lt n hq
  have hu : q*g = 2 * (n % Q) + k + 1 + Q * (2 * (n / Q)) := by
    rw [← hy, center, mul_left_comm Q 2]
    have := Nat.mod_add_div n Q
    omega
  rw [hu, Nat.dvd_add_left (dvd_mul_right _ _)]
  constructor
  · rintro ⟨z,hz⟩
    have h₁ : z < 3 := lt_of_mul_lt_mul_left (by omega : Q*z < Q*3) hq.le
    have h₂ : Q*z % 2 = z % 2 := by rw [Nat.mul_mod, hh, one_mul, Nat.mod_mod]
    rw [show z = 1 by omega, mul_one] at hz
    exact hz
  · intro h
    rw [h]

private theorem short_even {Q : ℕ} (hk : Even k) (ho : Odd Q)
    (hy : center n k = q * g) (hs : n % Q + k < Q) (hx : ¬ Q ∣ q * g)
    {d : ℕ} (hd : d ∣ Q) (hg : d ∣ g) :
    2 * d + k < Q := by
  let X := 2 * (n % Q) + k + 1
  have hq := Nat.odd_iff.mp ho
  have hp := Nat.even_iff.mp hk
  have hn : X ≠ Q := mt (rem_center hk ho (by omega) hy).mpr hx
  have hz : d ∣ X := by
    have hh : q*g = X + Q * (2 * (n / Q)) := by
      rw [← hy, center, mul_left_comm Q 2]
      have := Nat.mod_add_div n Q
      unfold X
      omega
    have hh' := dvd_mul_of_dvd_right hg q
    rw [hh, Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)] at hh'
    exact hh'
  have hc : Nat.Coprime 2 d :=
    Nat.Coprime.of_dvd_right hd (Nat.coprime_two_left.mpr ho)
  have hX : X % 2 = 1 := by unfold X; omega
  have h₀ : k < X ∧ X + k < 2*Q := by unfold X; omega
  rcases lt_or_gt_of_ne hn with ht|ht
  · have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt ht)
      (hc.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ Q-X) (Nat.dvd_sub hd hz))
    omega
  · have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt ht)
      (hc.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ X-Q) (Nat.dvd_sub hz hd))
    omega

/-- 两方向统一。若方向系数 R 的指数恰等于真实周期系数差的指数，
则对所有 Q=l^e ≥ k，中心尺度的指数均落在两种显式上界之一。 -/
theorem balanced_bound (hk : 2 ≤ k) (hpar : Even k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (heq : lcmInterval m k = lcmInterval n k)
    (hl : l.Prime) (ho : l ≠ 2) (hkq : k ≤ l ^ e) (hq : ¬ l ∣ q)
    (hr : R = p - q ∨ R = p + q)
    (hf : R.factorization l = (coef m n k - coef n m k).factorization l) :
    R.factorization l + g.factorization l < e ∨
      2 * l ^ g.factorization l + k < l ^ e := by
  have hab := strict (by omega : 0 < k) hm heq
  have hg := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [← hy]; unfold center; omega)
  have hC : signedGap (coef n m k) (coef m n k) 1 k = coef m n k - coef n m k := by
    unfold signedGap
    rw [one_pow,one_mul]
    omega
  have hC' : signedGap (coef n m k) (coef m n k) (-1) k = coef m n k - coef n m k := by
    unfold signedGap
    rw [hpar.neg_one_pow, one_mul]
    omega
  by_cases hR : R.factorization l + g.factorization l < e
  · exact Or.inl hR
  right
  have hh := direction_carry (C := coef m n k - coef n m k) hk hm hx hy heq hl ho hkq
    (hr.imp (fun h ↦ ⟨h,hC.symm⟩) (fun h ↦ ⟨h,hC'.symm⟩)) (le_of_not_gt hR)
  have hQ : Odd (l ^ e) := (hl.odd_of_ne_two ho).pow
  have he : g.factorization l < e := by
    by_contra! ht
    have hd := (hl.pow_dvd_iff_le_factorization hg.ne').mpr ht
    have hc := (rem_center hpar hQ hkq hy).mp (dvd_mul_of_dvd_right hd q)
    have := hh.mpr (by omega)
    omega
  have hn : ¬ l ^ e ∣ q * g := by
    intro hd
    have := ((hl.coprime_iff_not_dvd.mpr hq).pow_left e).dvd_of_dvd_mul_left hd
    exact he.not_ge ((hl.pow_dvd_iff_le_factorization hg.ne').mp this)
  apply short_even hpar hQ hy (by omega) hn (pow_dvd_pow l he.le)
  exact (hl.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl

/-- j 可以预先指定成任何已知整除 g 的指数。 -/
theorem balanced_reject {j : ℕ} (hk : 2 ≤ k) (hpar : Even k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (ho : l ≠ 2) (hkq : k ≤ l ^ e) (hq : ¬ l ∣ q)
    (hr : R = p - q ∨ R = p + q)
    (hf : R.factorization l = (coef m n k - coef n m k).factorization l)
    (hj : l ^ j ∣ g) (h₁ : e ≤ R.factorization l + j)
    (h₂ : l ^ e ≤ 2 * l ^ j + k) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro heq
  have hg := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [← hy]; unfold center; omega)
  have ht := (hl.pow_dvd_iff_le_factorization hg.ne').mp hj
  have hb := pow_le_pow_right₀ hl.one_lt.le ht
  have := balanced_bound hk hpar hm hx hy heq hl ho hkq hq hr hf
  omega

/-- k=l^e−1 时 j=0 即可。两个方向均排除任意正尺度。 -/
theorem below_power_reject (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hl : l.Prime) (ho : l ≠ 2) (hkq : k + 1 = l ^ e) (hq : ¬ l ∣ q)
    (hr : R = p - q ∨ R = p + q)
    (hf : R.factorization l = (coef m n k - coef n m k).factorization l)
    (hd : l ^ e ∣ R) :
    lcmInterval m k ≠ lcmInterval n k := by
  have hp : Even k := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp ((hl.odd_of_ne_two ho).pow : Odd (l ^ e))
    omega)
  have h₀ : q < p := Nat.lt_of_mul_lt_mul_right (show q*g < p*g by
    rw [← hx, ← hy]; unfold center; omega)
  have hz : 0 < R := by omega
  exact balanced_reject (j := 0) hk hp hm hx hy hl ho (by omega : k ≤ l ^ e)
    hq hr hf (by simp) (by simpa using (hl.pow_dvd_iff_le_factorization hz.ne').mp hd)
    (by rw [pow_zero]; omega)

end Erdos677.Ray
