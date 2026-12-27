module

public import LeanSmallProblems.Erdos677.RaySquare
public import LeanSmallProblems.Erdos677.RayStrip

/-!
# 奇素数幂长度的一位限制

固定真实系数后，若中心方向在模 l 下与系数比重合，
则它的提升必须落在由两个短余数确定的方向上。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {m n k l e p q g A B d : ℕ}

def halfRem (n k : ℕ) : ℤ := (↑(n % k) : ℤ) - ↑(k / 2)

theorem halfRem_bound (n : ℕ) (ho : Odd k) : 2 * |halfRem n k| < (k : ℤ) := by
  have ht := Nat.odd_iff.mp ho
  have := Nat.mod_lt n (by omega : 0 < k)
  unfold halfRem
  rcases le_total (0 : ℤ) (↑(n % k) - ↑(k / 2)) with h|h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

theorem halfRem_eq (ho : Odd k) (hy : center n k = q * g) :
    2 * (halfRem n k + k * (↑(n / k) + 1)) = (q : ℤ) * g := by
  have h₀ := Nat.odd_iff.mp ho
  have hx := Nat.mod_add_div n k
  unfold halfRem
  rw [← Nat.cast_mul, ← hy, center, mul_add (k : ℤ), ← Nat.cast_mul, mul_one]
  omega

theorem full_block_hit (hl : l.Prime) (hk : k = l ^ e)
    (h : lcmInterval m k = lcmInterval n k) :
    coef n m k * (m / k + 1) ≡ coef m n k * (n / k + 1) [MOD l] := by
  have hh := (collision_block (d := e) (s := 0) (u := 0) (v := 0) (a := 1)
    hl (by simp) (by simpa only [mul_one, add_zero] using hk) h 0 (by simp)).2
  simpa [shortSide, prodI, binBlock, hk, mul_comm] using hh

/-- 当 A p ≡ (B + l d) q 模 l k 时，两个短余数满足同一个提升关系。 -/
theorem lift_relation (hl : l.Prime) (ho : l ≠ 2) (hk : k = l ^ e)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (h : lcmInterval m k = lcmInterval n k)
    (hd : coef n m k * p ≡ (coef m n k + l * d) * q [MOD k * l]) :
    (coef n m k : ℤ) * halfRem m k ≡
      (↑(coef m n k) + (l : ℤ) * d) * halfRem n k [ZMOD (k : ℤ) * l] := by
  have hodd : Odd k := hk.symm ▸ (hl.odd_of_ne_two ho).pow
  let A := coef n m k
  let B := coef m n k
  have hh : A * (m / k + 1) ≡ (B + l * d) * (n / k + 1) [MOD l] := by
    have hb : B ≡ B + l * d [MOD l] := by simp [Nat.ModEq]
    exact (full_block_hit hl hk h).trans (hb.mul_right _)
  have hc : (k * l).Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact hodd.mul (hl.odd_of_ne_two ho)
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hd
  obtain ⟨w,hw⟩ := Nat.modEq_iff_dvd.mp hh
  unfold A B at hw
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hz hw
  apply Int.modEq_iff_dvd.mpr
  apply (show IsCoprime ((k : ℤ) * l) 2 by exact_mod_cast hc.isCoprime).dvd_of_dvd_mul_left
  refine ⟨z * g - 2 * w, ?_⟩
  linear_combination (g : ℤ) * hz - 2 * (k : ℤ) * hw +
    ((coef m n k : ℤ) + l * d) * halfRem_eq hodd hy -
    (coef n m k : ℤ) * halfRem_eq hodd hx

/-- 长度恰为素数幂时，零余数会强迫更高一位的系数同余。 -/
theorem lift_nonzero (hl : l.Prime) (ho : l ≠ 2) (hk : k = l ^ e)
    (hk₀ : 2 ≤ k) (hq : ¬ l ∣ q)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (h : lcmInterval m k = lcmInterval n k)
    (hneq : ¬ coef n m k * p ≡ coef m n k * q [MOD l ^ 2]) :
    halfRem n k ≠ 0 := by
  intro hz
  have hodd : Odd k := hk.symm ▸ (hl.odd_of_ne_two ho).pow
  have hm := halfRem_eq hodd hy
  rw [hz, zero_add, ← Nat.cast_mul, ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
    ← Nat.cast_mul, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Nat.cast_inj] at hm
  have hd : k ∣ g := by
    have hc : k.Coprime q := hk.symm ▸ (hl.coprime_iff_not_dvd.mpr hq).pow_left e
    apply hc.dvd_of_dvd_mul_left
    rw [← hm]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hL : offsetLcm k ∣ Nat.lcmUpto (k - 1) := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨_,_⟩ := mem_Ioc.mp hi
    exact Cross.upto (by omega) (by omega)
  have hw : l ∣ reducedScale g k := by
    by_contra hh
    have hc : k.Coprime (reducedScale g k) :=
      hk.symm ▸ (hl.coprime_iff_not_dvd.mpr hh).pow_left e
    have hg : g.gcd (offsetLcm k) * reducedScale g k = g :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [← hg] at hd
    have ht := (hc.dvd_of_dvd_mul_right hd).trans ((Nat.gcd_dvd_right _ _).trans hL)
    rw [hk, hl.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
      Nat.factorization_lcmUpto _ hl] at ht
    rw [← hk] at ht
    exact (Nat.log_lt_of_lt_pow (by omega : k - 1 ≠ 0) (by omega : k - 1 < l ^ e)).not_ge ht
  apply hneq
  simpa only [Nat.odd_iff.mp hodd, pow_one] using
    (reduced_mod hx hy h).of_dvd (pow_dvd_pow_of_dvd hw 2)

private theorem positive_digit {x y : ℤ} (hl : l.Prime) (hd : ¬ l ∣ d) (hy : 0 < y)
    (h₁ : 2 * |x| < (l : ℤ)) (h₂ : 2 * y < (l : ℤ))
    (hc : x ≡ (2 + (l : ℤ) * d) * y [ZMOD (l : ℤ) * l]) :
    (l : ℤ) < 4 * y ∧ (l : ℤ) ∣ (d : ℤ) * y + 1 := by
  obtain ⟨t,ht⟩ := hc.dvd
  let j := (l : ℤ) * t - d * y
  have h : 2 * y - x = (l : ℤ) * j := by unfold j; linear_combination ht
  have hp : 0 < (l : ℤ) := by exact_mod_cast hl.pos
  have hx := le_abs_self x
  have hx' := neg_le_abs x
  have hu : -1 < j := lt_of_mul_lt_mul_left (by rw [mul_neg_one]; omega :
    (l : ℤ) * -1 < (l : ℤ) * j) hp.le
  have hv : j < 2 := lt_of_mul_lt_mul_left (by omega :
    (l : ℤ) * j < (l : ℤ) * 2) hp.le
  have hn : j ≠ 0 := by
    intro hz
    have hh : (l : ℤ) ∣ y := by
      apply (hl.coprime_iff_not_dvd.mpr hd).isCoprime.dvd_of_dvd_mul_left
      exact ⟨t,(sub_eq_zero.mp hz).symm⟩
    have := Int.le_of_dvd hy hh
    omega
  have hj : j = 1 := by omega
  rw [hj, mul_one] at h
  refine ⟨by omega, t, ?_⟩
  unfold j at hj
  omega

/-- 系数比 1:2 时，非零提升 d 的负逆元只能落在 (l/4, l/2)。
不对起点作额外的高度或次序限制。 -/
theorem prime_lift_quarter (hl : l.Prime) (ho : l ≠ 2) (hq : ¬ l ∣ q)
    (hx : center m l = p * g) (hy : center n l = q * g)
    (hA : coef n m l = 1) (hB : coef m n l = 2) (hd : ¬ l ∣ d)
    (hp : p ≡ (2 + l * d) * q [MOD l * l]) (h : lcmInterval m l = lcmInterval n l) :
    let z := |halfRem n l|
    (l : ℤ) < 4 * z ∧ 2 * z < (l : ℤ) ∧ (l : ℤ) ∣ (d : ℤ) * z + 1 := by
  have h₀ : ¬ coef n m l * p ≡ coef m n l * q [MOD l ^ 2] := by
    rw [hA,hB,one_mul,sq]
    intro ht
    have hh := hp.symm.trans ht
    rw [add_mul] at hh
    have hh' : l * l ∣ l * d * q := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact Nat.ModEq.add_left_cancel' (2 * q) (by simpa using hh)
    rw [mul_assoc, Nat.mul_dvd_mul_iff_left hl.pos] at hh'
    exact hd ((hl.dvd_mul.mp hh').resolve_right hq)
  have hc := lift_relation (d := d) hl ho (pow_one l).symm hx hy h
    (by rw [hA,hB,one_mul]; exact hp)
  rw [hA,hB,Nat.cast_one,one_mul,Nat.cast_two] at hc
  have hn := lift_nonzero hl ho (pow_one l).symm hl.two_le hq hx hy h h₀
  have hm₀ := halfRem_bound m (hl.odd_of_ne_two ho)
  have hn₀ := halfRem_bound n (hl.odd_of_ne_two ho)
  intro z
  suffices (l : ℤ) < 4 * z ∧ (l : ℤ) ∣ (d : ℤ) * z + 1 from ⟨this.1,hn₀,this.2⟩
  unfold z
  rcases lt_or_gt_of_ne hn with hh|hh
  · rw [abs_of_neg hh] at hn₀ ⊢
    apply positive_digit (x := -halfRem m l) hl hd (by omega)
      (by rwa [abs_neg]) hn₀
    rw [mul_neg]
    exact hc.neg
  · rw [abs_of_pos hh] at hn₀ ⊢
    exact positive_digit hl hd hh hm₀ hn₀ hc

/-- 对固定素数长度，任何由碰撞给出的非零 d 的集合都服从同一个计数界。
不要求这些见证共用起点、方向或尺度。 -/
theorem quarter_count {S : Finset ℕ} (hl : l.Prime) (ho : l ≠ 2)
    (h : ∀ d ∈ S, 0 < d ∧ d < l ∧ ∃ m n p q g : ℕ,
      ¬ l ∣ q ∧ center m l = p * g ∧ center n l = q * g ∧
      coef n m l = 1 ∧ coef m n l = 2 ∧ p ≡ (2 + l * d) * q [MOD l * l] ∧
      lcmInterval m l = lcmInterval n l) :
    S.card ≤ l / 2 - l / 4 := by
  have odd := Nat.odd_iff.mp (hl.odd_of_ne_two ho)
  have hw : ∀ d ∈ S, ∃ z ∈ Ioc (l / 4) (l / 2), l ∣ d * z + 1 := by
    intro d hd
    obtain ⟨hd₀,hd₁,m,n,p,q,g,hq,hx,hy,hA,hB,hp,he⟩ := h d hd
    have hn : ¬ l ∣ d := fun hh ↦ hd₁.not_ge (Nat.le_of_dvd hd₀ hh)
    obtain ⟨ht,hu,hv⟩ := prime_lift_quarter hl ho hq hx hy hA hB hn hp he
    have := Int.natCast_natAbs (halfRem n l)
    refine ⟨(halfRem n l).natAbs, mem_Ioc.mpr (by omega), ?_⟩
    rwa [← Int.natCast_dvd_natCast,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Int.natCast_natAbs]
  choose! z hz hv using hw
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn z (fun d hd ↦ hz d hd)
  intro a ha b hb he
  have hu := Nat.modEq_zero_iff_dvd.mpr (hv a ha)
  have ht := Nat.modEq_zero_iff_dvd.mpr (hv b hb)
  rw [← he] at ht
  have hc : l.Coprime (z a) := by
    apply hl.coprime_iff_not_dvd.mpr
    have h₀ := mem_Ioc.mp (hz a ha)
    intro hh
    have := Nat.le_of_dvd (by omega : 0 < z a) hh
    omega
  exact (Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
    ((Nat.ModEq.refl 1).add_right_cancel (hu.trans ht.symm))).eq_of_lt_of_lt
      (h a ha).2.1 (h b hb).2.1

/-- 同一个 d 还确定互补平方的一个剩余类。不必知道短余数的符号。 -/
theorem prime_lift_complement {t G : ℕ} (hl : l.Prime) (ho : l ≠ 2) (hq : ¬ l ∣ q)
    (hx : center m l = p * g) (hy : center n l = q * g)
    (hA : coef n m l = 1) (hB : coef m n l = 2) (hd : ¬ l ∣ d)
    (hp : p ≡ (2 + l * d) * q [MOD l * l]) (h : lcmInterval m l = lcmInterval n l)
    (hgt : g * t = G) : 4 * t ^ 2 ≡ (q * G * d) ^ 2 [MOD l] := by
  have hv := (prime_lift_quarter hl ho hq hx hy hA hB hd hp h).2.2
  have hh : (-1 : ℤ) ≡ d * |halfRem n l| [ZMOD l] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact hv
  have hh' := hh.pow 2
  rw [mul_pow,sq_abs,neg_sq,one_pow] at hh'
  have hc : 2 * halfRem n l ≡ (q : ℤ) * g [ZMOD l] := by
    rw [Int.modEq_iff_dvd, ← halfRem_eq (hl.odd_of_ne_two ho) hy, mul_add,
      add_sub_cancel_left, mul_left_comm]
    exact dvd_mul_right _ _
  rw [← hgt, ← Int.natCast_modEq_iff]
  push_cast
  calc
    _ ≡ (4 : ℤ) * t ^ 2 * (d ^ 2 * (halfRem n l) ^ 2) [ZMOD l] := by
      simpa only [mul_one] using hh'.mul_left (4 * (t : ℤ) ^ 2)
    _ = (2 * halfRem n l * ((t : ℤ) * d)) ^ 2 := by ring
    _ ≡ ((q : ℤ) * g * (t * d)) ^ 2 [ZMOD l] := (hc.mul_right _).pow 2
    _ = _ := by ring

end Erdos677.Ray
