module

public import LeanSmallProblems.Erdos677.RaySmallBand

/-!
# 奇素数幂两侧的有符号短关系

对于 k = Q ± 1，一旦区间首项的权重满足对应同余，低尺度分支都会
要求 q(⌊m/Q⌋+1) ≡ p(⌊n/Q⌋+1)。这与异奇偶的有符号短关系冲突。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k l e Q m n g p q A B : ℕ} {u v : ℤ}

/-- 补一项到完整素数幂，消掉 g 与 Q 的公因数后保留至少一层同余。 -/
theorem minus_block_hit (hl : l.Prime) (hk : k + 1 = l ^ e)
    (hx : center m k = p * g) (hy : center n k = q * g) (hg : ¬ l ^ e ∣ g)
    (h : prodI m k * A = prodI n k * B) :
    A * q * (m / l ^ e + 1) ≡ B * p * (n / l ^ e + 1) [MOD l] := by
  obtain ⟨i, j, hi, hj, hij, hu⟩ :=
    block_relation (d := e) (s := 0) (u := 1) (v := 0) (a := 1) hl
      (by simp) (by simpa using hk) h
  simp only [shortSide, binBlock, Nat.choose_one_right, prodI, mul_one, add_zero] at hu
  simp only [zero_add, pow_one] at hij
  let T := l ^ e
  have h₀ (x r : ℕ) (hc : center x k = r * g) :
      2 * (x + k + 1) = r * g + T := by
    unfold T
    unfold center at hc
    omega
  have h₁ : g * (i * (A * q * (m / T + 1))) + T * (i * A * (m / T + 1)) =
      g * (j * (B * p * (n / T + 1))) + T * (j * B * (n / T + 1)) := by
    calc
      _ = (q * g + T) * (i * A * (m / T + 1)) := by ring
      _ = (p * g + T) * (j * B * (n / T + 1)) := by
        rw [← h₀ n q hy, ← h₀ m p hx]
        change i * ((m / T + 1) * (A * (n + k + 1))) =
          j * ((n / T + 1) * (B * (m + k + 1))) at hu
        linear_combination 2 * hu
      _ = _ := by ring
  have h₂ : g * (i * (A * q * (m / T + 1))) ≡
      g * (j * (B * p * (n / T + 1))) [MOD T] := by
    apply Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right T
      (i * A * (m / T + 1))) |>.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right T
        (j * B * (n / T + 1)))).symm)
    rw [h₁]
  have ht := h₂.cancel_left_div_gcd (pow_pos hl.pos e)
  have hd : l ∣ T / T.gcd g := by
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hl).mp
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left T g))
    rw [ha]
    apply dvd_pow_self
    rintro rfl
    rw [pow_zero] at ha
    have hh := Nat.mul_div_cancel' (Nat.gcd_dvd_left T g)
    rw [ha, mul_one] at hh
    have ht' := Nat.gcd_dvd_right T g
    rw [hh] at ht'
    exact hg ht'
  exact Nat.ModEq.cancel_left_of_coprime hi.gcd_eq_one
    ((ht.of_dvd hd).trans (hij.symm.mul_right _))

private theorem short_remainder (hQ : Odd Q) (hk : k + 1 = Q ∨ k = Q + 1)
    (hx : center m k = p * g) (hd : ¬ Q ∣ p * g) :
    let r := (p : ℤ) * g - 2 * Q * (↑(m / Q + 1 : ℕ) : ℤ)
    |r| < Q ∧ r % 2 = 1 := by
  intro r
  have hq : 0 < Q := by have := Nat.odd_iff.mp hQ; omega
  have hm := Nat.mul_div_le m Q
  have hm' := Nat.lt_mul_div_succ m hq
  have hx₀ : (p * g) % 2 = 1 := by
    rw [← hx]
    unfold center
    have := Nat.odd_iff.mp hQ
    omega
  have hv : r = ↑(p * g : ℕ) - 2 * ↑(Q * (m / Q + 1) : ℕ) := by
    unfold r
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
  have hs : ¬ (Q : ℤ) ∣ r := by
    rw [hv, Nat.cast_mul Q, ← mul_assoc]
    have ht : (Q : ℤ) ∣ 2 * Q * ↑(m / Q + 1 : ℕ) :=
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [dvd_sub_left ht, Int.natCast_dvd_natCast]
    exact hd
  have hn : r ≠ Q := fun he ↦ hs (he ▸ dvd_refl _)
  have hn' : r ≠ -(Q : ℤ) := fun he ↦ hs (he ▸ dvd_neg.mpr (dvd_refl _))
  unfold center at hx
  rw [mul_add Q, mul_one] at hm' hv
  rw [abs_lt]
  omega

/-- 正负系数均可。两个中心余数绝对值严格小于 Q，
异奇偶排除零，小于等于 l 的长度排除其余 lQ 倍数。 -/
theorem signed_short_parity (hQ : Odd Q) (hk : k + 1 = Q ∨ k = Q + 1)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : ¬ Q ∣ p * g) (hq : ¬ Q ∣ q * g)
    (hsize : |u| + |v| ≤ (l : ℤ)) (hodd : Odd (u + v))
    (hd : v * p ≡ u * q [ZMOD (l : ℤ) * Q]) :
    ¬ v * ↑(m / Q + 1 : ℕ) ≡ u * ↑(n / Q + 1 : ℕ) [ZMOD (l : ℤ)] := by
  intro h
  let M : ℤ := ↑(m / Q + 1 : ℕ)
  let N : ℤ := ↑(n / Q + 1 : ℕ)
  let r := (p : ℤ) * g - 2 * Q * M
  let s := (q : ℤ) * g - 2 * Q * N
  have hr : |r| < Q ∧ r % 2 = 1 := short_remainder hQ hk hx hp
  have hs : |s| < Q ∧ s % 2 = 1 := short_remainder hQ hk hy hq
  have h₁ : (l : ℤ) * Q ∣ v * r - u * s := by
    have ht : (l : ℤ) ∣ v * M - u * N := h.symm.dvd
    have ht' : (l : ℤ) * Q ∣ Q * (v * M - u * N) := by
      rw [mul_comm (l : ℤ)]
      exact mul_dvd_mul_left _ ht
    rw [show v * r - u * s = (v * p - u * q) * g - 2 * (Q * (v * M - u * N)) by
      unfold r s
      ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd.symm.dvd _) (dvd_mul_of_dvd_right ht' _)
  have ho := Int.odd_iff.mp hodd
  have hb : |v * r - u * s| < (l : ℤ) * Q := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul, abs_mul]
    have hv : 0 < |u| + |v| := by
      have := abs_nonneg u
      have := abs_nonneg v
      have := le_abs_self u
      have := le_abs_self v
      have := neg_le_abs u
      have := neg_le_abs v
      omega
    have hr' : |r| ≤ (Q : ℤ) - 1 := by omega
    have hs' : |s| ≤ (Q : ℤ) - 1 := by omega
    nlinarith only [mul_le_mul_of_nonneg_left hr' (abs_nonneg v),
      mul_le_mul_of_nonneg_left hs' (abs_nonneg u), hv,
      mul_le_mul_of_nonneg_right hsize (Int.natCast_nonneg Q)]
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (by positivity : 0 ≤ (l : ℤ) * Q)]
    exact hb)
  have hv : v * r % 2 = v % 2 := by rw [Int.mul_emod, hr.2, mul_one, Int.emod_emod]
  have hu : u * s % 2 = u % 2 := by rw [Int.mul_emod, hs.2, mul_one, Int.emod_emod]
  omega

private theorem neighbor_hit (hl : l.Prime) (hx : center m k = p * g)
    (hy : center n k = q * g) (hg : ¬ l ^ e ∣ g)
    (hp : ¬ l ∣ p) (ha : ¬ l ∣ A)
    (hk : (k + 1 = l ^ e ∧ A ≡ B [MOD l]) ∨
      (k = l ^ e + 1 ∧ A * p ^ 2 ≡ B * q ^ 2 [MOD l]))
    (h : prodI m k * A = prodI n k * B) :
    q * (m / l ^ e + 1) ≡ p * (n / l ^ e + 1) [MOD l] := by
  let M := m / l ^ e + 1
  let N := n / l ^ e + 1
  have hc := hl.coprime_iff_not_dvd.mpr ha
  rcases hk with ⟨hk, hab⟩ | ⟨hk, hw⟩
  · apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [← mul_assoc, ← mul_assoc]
    exact (minus_block_hit hl hk hx hy hg h).trans ((hab.symm.mul_right _).mul_right _)
  · apply Nat.ModEq.cancel_left_of_coprime
      (hc.mul_right ((hl.coprime_iff_not_dvd.mpr hp).pow_right 2)).gcd_eq_one
    calc
      _ = A * p * M * (p * q) := by unfold M; ring
      _ ≡ B * q * N * (p * q) [MOD l] := (small_block_hit hl hk hx hy hg h).mul_right _
      _ = B * q ^ 2 * (p * N) := by ring
      _ ≡ A * p ^ 2 * (p * N) [MOD l] := hw.symm.mul_right _

/-- 双侧共用的低尺度排除。允许任意符号，不要求两端的短系数互素。 -/
theorem neighbor_short_forced (hl : l.Prime) (ho : l ≠ 2)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : ¬ l ∣ p) (hq : ¬ l ∣ q) (ha : ¬ l ∣ A)
    (hsize : |u| + |v| ≤ (l : ℤ)) (hodd : Odd (u + v))
    (hd : v * p ≡ u * q [ZMOD (l : ℤ) * ↑(l ^ e : ℕ)])
    (hk : (k + 1 = l ^ e ∧ A ≡ B [MOD l]) ∨
      (k = l ^ e + 1 ∧ A * p ^ 2 ≡ B * q ^ 2 [MOD l]))
    (h : prodI m k * A = prodI n k * B) : l ^ e ∣ g := by
  by_contra hg
  let M := m / l ^ e + 1
  let N := n / l ^ e + 1
  have hq₀ := hl.coprime_iff_not_dvd.mpr hq
  have hg₁ : ¬ l ^ e ∣ p * g :=
    fun h₁ ↦ hg (((hl.coprime_iff_not_dvd.mpr hp).pow_left e).dvd_of_dvd_mul_left h₁)
  have hg₂ : ¬ l ^ e ∣ q * g := fun h₂ ↦ hg ((hq₀.pow_left e).dvd_of_dvd_mul_left h₂)
  apply signed_short_parity (hl.odd_of_ne_two ho).pow
    (hk.imp And.left And.left) hx hy hg₁ hg₂ hsize hodd hd
  have hc : (q : ℤ) * M ≡ (p : ℤ) * N [ZMOD (l : ℤ)] := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Int.modEq_iff_dvd, ← Nat.modEq_iff_dvd]
    exact neighbor_hit hl hx hy hg hp ha hk h
  have ht : (q : ℤ) * (v * M) ≡ (q : ℤ) * (u * N) [ZMOD (l : ℤ)] := by
    calc
      _ = v * ((q : ℤ) * M) := by ring
      _ ≡ v * ((p : ℤ) * N) [ZMOD (l : ℤ)] := hc.mul_left _
      _ = v * p * N := by ring
      _ ≡ u * q * N [ZMOD (l : ℤ)] := (hd.of_dvd (dvd_mul_right _ _)).mul_right _
      _ = _ := by ring
  apply Int.modEq_iff_dvd.mpr
  apply hq₀.isCoprime.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact ht.dvd

/-- 当奇素数幂超过长度又整除中心尺度时，J 必含该素数的平方。 -/
theorem beyond_length_square (hl : l.Prime) (hk : 3 ≤ k) (h₀ : k < l ^ e)
    (hm : n + k ≤ m) (hx : center m k = p * g) (hy : center n k = q * g)
    (hg : l ^ e ∣ g) (h : lcmInterval m k = lcmInterval n k) :
    l ^ 2 ∣ strippedDiff k (coef n m k) (coef m n k) p q := by
  have hg₀ := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hf := (Nat.factorization_le_iff_dvd (offsetLcm_pos k).ne'
    (Nat.lcmUpto_pos _).ne').mpr (offset_dvd_length k) l
  rw [Nat.factorization_lcmUpto _ hl] at hf
  have h₁ := Nat.log_lt_of_lt_pow (by omega : k ≠ 0) h₀
  have h₂ := (hl.pow_dvd_iff_le_factorization hg₀.ne').mp hg
  have hw : l ∣ reducedScale g k := by
    by_contra hbad
    have hz := Nat.factorization_eq_zero_of_not_dvd hbad
    rw [reducedScale, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hg₀.ne' (offsetLcm_pos _).ne', Finsupp.inf_apply] at hz
    omega
  apply Dvd.dvd.trans (pow_dvd_pow_of_dvd hw 2)
  apply Dvd.dvd.trans _ (Nat.gcd_dvd_left _ (sqScale g k ^ 2))
  rw [moment_exact hk hm h hx hy]
  exact dvd_mul_right _ _

/-- 奇素数幂两侧的全高度检验。两侧分别使用不同的权重同余与高尺度条件。 -/
theorem neighbor_short_obstruction (hl : l.Prime) (ho : l ≠ 2) (he : 0 < e)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : ¬ l ∣ p) (hq : ¬ l ∣ q) (ha : ¬ l ∣ coef n m k)
    (hsize : |u| + |v| ≤ (l : ℤ)) (hodd : Odd (u + v))
    (hd : v * p ≡ u * q [ZMOD (l : ℤ) * ↑(l ^ e : ℕ)])
    (hk : (k + 1 = l ^ e ∧ coef n m k ≡ coef m n k [MOD l] ∧ 3 ≤ k ∧ n + k ≤ m ∧
      ¬ l ^ 2 ∣ strippedDiff k (coef n m k) (coef m n k) p q) ∨
      (k = l ^ e + 1 ∧ coef n m k * p ^ 2 ≡ coef m n k * q ^ 2 [MOD l] ∧
      ¬ coef n m k ≡ coef m n k [MOD l])) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro h
  have hh := (exact_ratio _ _ _).mp h
  have hg := neighbor_short_forced hl ho hx hy hp hq ha hsize hodd hd
    (hk.imp (fun h₁ ↦ ⟨h₁.1, h₁.2.1⟩) (fun h₂ ↦ ⟨h₂.1, h₂.2.1⟩)) hh
  rcases hk with ⟨hk, _, hk₀, hm, hj⟩ | ⟨hk, hw, hn⟩
  · exact hj (beyond_length_square hl hk₀ (by omega : k < l ^ e) hm hx hy hg h)
  · exact hn (endpoint_weight hl ho he hk hx hy hg hw hh)

end Erdos677.Ray
