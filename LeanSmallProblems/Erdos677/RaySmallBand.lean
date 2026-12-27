module

public import LeanSmallProblems.Erdos677.RaySquare
public import LeanSmallProblems.Erdos677.RayStrip

/-!
# 紧邻素数幂时用短整系数关系排除整条方向

整块压缩处理未被 Q 整除的尺度，配对积处理被 Q 整除的尺度。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k l e Q m n g p q u v A B : ℕ}

private theorem short_cancel {a b : ℕ} (hl : l.Prime) (hg : ¬ l ^ e ∣ g)
    (h : g * a ≡ g * b [MOD l ^ e]) : a ≡ b [MOD l] := by
  have hp := pow_pos hl.pos e
  have ht := h.cancel_left_div_gcd hp
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hl).mp (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (l ^ e) g))
  apply ht.of_dvd
  rw [he]
  apply dvd_pow_self
  rintro rfl
  rw [pow_zero] at he
  have hx := Nat.mul_div_cancel' (Nat.gcd_dvd_left (l ^ e) g)
  rw [he, mul_one] at hx
  exact hg (hx ▸ Nat.gcd_dvd_right (l ^ e) g)

/-- 若 Q 不整除 g，两个短段商必须满足模 l 的线性同余。 -/
theorem small_block_hit (hl : l.Prime) (hk : k = l ^ e + 1)
    (hx : center m k = p * g) (hy : center n k = q * g) (hg : ¬ l ^ e ∣ g)
    (h : prodI m k * A = prodI n k * B) :
    A * p * (m / l ^ e + 1) ≡ B * q * (n / l ^ e + 1) [MOD l] := by
  obtain ⟨i,j,hi,hj,hij,hu⟩ :=
    block_relation (d := e) (s := 0) (u := 0) (v := 1) (a := 1) hl
      (by simp) (by simpa using hk) h
  simp only [shortSide, binBlock, Nat.choose_one_right, prodI, mul_one, add_zero] at hu
  simp only [zero_add, pow_one] at hij
  let T := l ^ e
  have h₀ (x r : ℕ) (hc : center x k = r * g) :
      2 * (x + T + 1) = r * g + T := by
    unfold T
    unfold center at hc
    omega
  have h₁ : g * (i * (A * p * (m / T + 1))) + T * (i * A * (m / T + 1)) =
      g * (j * (B * q * (n / T + 1))) + T * (j * B * (n / T + 1)) := by
    calc
      _ = (p * g + T) * (i * A * (m / T + 1)) := by ring
      _ = (q * g + T) * (j * B * (n / T + 1)) := by
        rw [← h₀ m p hx, ← h₀ n q hy]
        change i * ((m / T + 1) * (A * (m + T + 1))) =
          j * ((n / T + 1) * (B * (n + T + 1))) at hu
        linear_combination 2 * hu
      _ = _ := by ring
  have h₂ : g * (i * (A * p * (m / T + 1))) ≡
      g * (j * (B * q * (n / T + 1))) [MOD T] := by
    apply Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right T
      (i * A * (m / T + 1))) |>.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right T
        (j * B * (n / T + 1)))).symm)
    rw [h₁]
  exact Nat.ModEq.cancel_left_of_coprime hi.gcd_eq_one
    ((short_cancel hl hg h₂).trans (hij.symm.mul_right _))

/-- 短整数关系与短段商同余冲突。中心余数落在 (-Q,Q]，
单侧的严格界和两系数均为正已经足够。 -/
theorem short_parity (hQ : Odd Q) (hk : k = Q + 1)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hu : 0 < u) (hv : 0 < v) (hb : u + v ≤ l) (ho : Odd (u + v))
    (hd : v * p ≡ u * q [MOD l * Q]) :
    ¬ v * (m / Q + 1) ≡ u * (n / Q + 1) [MOD l] := by
  intro h
  let M := m / Q + 1
  let N := n / Q + 1
  have hq : 0 < Q := by have := Nat.odd_iff.mp hQ; omega
  have hs (x r : ℕ) (hc : center x k = r * g) :
      r * g ≤ 2 * Q * (x / Q + 1) + Q ∧ 2 * Q * (x / Q + 1) < r * g + Q := by
    have h₁ := Nat.mul_div_le x Q
    have h₂ := Nat.lt_mul_div_succ x hq
    unfold center at hc
    rw [mul_add, mul_one] at h₂
    rw [mul_assoc 2 Q, mul_add Q, mul_one]
    omega
  obtain ⟨hm₁,hm₂⟩ := hs m p hx
  obtain ⟨hn₁,hn₂⟩ := hs n q hy
  have h₁ : v * (p * g) + 2 * Q * (u * N) ≡
      u * (q * g) + 2 * Q * (v * M) [MOD l * Q] := by
    have ht := (h.symm.mul_left' Q).mul_left 2
    rw [mul_comm Q l, ← mul_assoc 2 Q, ← mul_assoc 2 Q] at ht
    simpa only [mul_assoc v p, mul_assoc u q] using (hd.mul_right g).add ht
  have hm₀ : 2 * Q * M = 2 * Q * (m / Q + 1) := rfl
  have hn₀ : 2 * Q * N = 2 * Q * (n / Q + 1) := rfl
  rw [← hm₀] at hm₁ hm₂
  rw [← hn₀] at hn₁ hn₂
  have he := h₁.eq_of_abs_lt (by
    rw [abs_lt]
    constructor
    · rw [neg_lt_sub_iff_lt_add]
      exact_mod_cast (show v * (p * g) + 2 * Q * (u * N) <
          l * Q + (u * (q * g) + 2 * Q * (v * M)) by
        nlinarith only [Nat.mul_le_mul_left v hm₁, Nat.mul_lt_mul_of_pos_left hn₂ hu,
          Nat.mul_le_mul_right Q hb])
    · rw [sub_lt_iff_lt_add]
      exact_mod_cast (show u * (q * g) + 2 * Q * (v * M) <
          l * Q + (v * (p * g) + 2 * Q * (u * N)) by
        nlinarith only [Nat.mul_le_mul_left u hn₁, Nat.mul_lt_mul_of_pos_left hm₂ hv,
          Nat.mul_le_mul_right Q hb]))
  have hp : (p * g) % 2 = 1 := by
    rw [← hx]
    unfold center
    have := Nat.odd_iff.mp hQ
    omega
  have hq₀ : (q * g) % 2 = 1 := by
    rw [← hy]
    unfold center
    have := Nat.odd_iff.mp hQ
    omega
  have hp' : v * (p * g) % 2 = v % 2 := by rw [Nat.mul_mod, hp, mul_one, Nat.mod_mod]
  have hq' : u * (q * g) % 2 = u % 2 := by rw [Nat.mul_mod, hq₀, mul_one, Nat.mod_mod]
  rw [mul_assoc 2 Q, mul_assoc 2 Q] at he
  have := Nat.odd_iff.mp ho
  omega

private theorem align_short {M N : ℕ} (hu : l.Coprime u) (hq : l.Coprime q)
    (ha : l.Coprime A) (hd : v * p ≡ u * q [MOD l]) (hab : A * u ^ 2 ≡ B * v ^ 2 [MOD l])
    (hh : A * p * M ≡ B * q * N [MOD l]) : v * M ≡ u * N [MOD l] := by
  apply Nat.ModEq.cancel_left_of_coprime ((ha.mul_right hu).mul_right hq).gcd_eq_one
  calc
    _ = u * q*(A * v * M) := by ring
    _ ≡ v * p*(A * v * M) [MOD l] := hd.symm.mul_right _
    _ = A * p * M * v ^ 2 := by ring
    _ ≡ B * q * N * v ^ 2 [MOD l] := hh.mul_right _
    _ = B * v ^ 2*(q * N) := by ring
    _ ≡ A * u ^ 2*(q * N) [MOD l] := hab.symm.mul_right _
    _ = _ := by ring

/-- 短关系和权重配合时，整条方向上的小尺度分支都被排除。 -/
theorem short_forced (hl : l.Prime) (ho : l ≠ 2) (hk : k = l ^ e + 1)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hu : 0 < u) (hv : 0 < v) (hb : u + v ≤ l) (hodd : Odd (u + v))
    (hq : ¬ l ∣ q) (ha : ¬ l ∣ A)
    (hd : v * p ≡ u * q [MOD l * l ^ e]) (hab : A * u ^ 2 ≡ B * v ^ 2 [MOD l])
    (h : prodI m k * A = prodI n k * B) : l ^ e ∣ g := by
  by_contra hg
  apply short_parity (hl.odd_of_ne_two ho).pow hk hx hy hu hv hb hodd hd
  exact align_short (hl.coprime_iff_not_dvd.mpr (fun h ↦ by
    have := Nat.le_of_dvd hu h
    omega)) (hl.coprime_iff_not_dvd.mpr hq) (hl.coprime_iff_not_dvd.mpr ha)
    (hd.of_mul_right _) hab (small_block_hit hl hk hx hy hg h)

/-- 当 Q 整除 g 时，Ap² ≡ Bq² 强迫 A ≡ B，不要求两个区间有先后顺序。 -/
theorem endpoint_weight (hl : l.Prime) (ho : l ≠ 2) (he : 0 < e)
    (hk : k = l ^ e + 1) (hx : center m k = p * g) (hy : center n k = q * g)
    (hg : l ^ e ∣ g) (hw : A * p ^ 2 ≡ B * q ^ 2 [MOD l])
    (h : prodI m k * A = prodI n k * B) : A ≡ B [MOD l] := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hg₀ := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hu := endpoint_unit hl ho he hk hg hg₀
  have hv : (offsetUnit g k : ZMod l) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hu
  have hk₀ : 2 ≤ k := by have := pow_pos hl.pos e; omega
  have hpar : k % 2 = 0 := by
    obtain ⟨b,hb⟩ := ((hl.odd_of_ne_two ho).pow : Odd (l ^ e))
    omega
  have hh := centered_pairs hx hy (paired_from_product hx hy h)
  simp only [hpar, pow_zero, mul_one] at hh
  have hv₁ := congrArg (Int.cast : ℤ → ZMod l) hh
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    endpoint_product hl hk hk₀ g p, endpoint_product hl hk hk₀ g q,
    mul_right_comm, mul_right_comm _ _ (B : ZMod l)] at hv₁
  have ht := mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hv)) hv₁
  rw [← ZMod.natCast_eq_natCast_iff] at hw ⊢
  push_cast at hw
  apply mul_left_cancel₀ (pow_ne_zero 2 hv)
  linear_combination ht + ((reducedScale g k : ZMod l) * offsetQuot k 1)^2 * hw

/-- 一个奇偶相反的短关系配合模 l 的平方权重，排除所有高度。
只要求 l 不整除 A 和 q，长度由任意奇素数的正次幂确定。 -/
theorem short_obstruction (hl : l.Prime) (ho : l ≠ 2) (he : 0 < e)
    (hk : k = l ^ e + 1) (hx : center m k = p * g) (hy : center n k = q * g)
    (hu : 0 < u) (hv : 0 < v) (hb : u + v ≤ l) (hodd : Odd (u + v))
    (hq : ¬ l ∣ q) (ha : ¬ l ∣ coef n m k)
    (hd : v * p ≡ u * q [MOD l * l ^ e])
    (hab : coef n m k * u ^ 2 ≡ coef m n k * v ^ 2 [MOD l])
    (hne : ¬ u ^ 2 ≡ v ^ 2 [MOD l]) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro hh
  let A := coef n m k
  let B := coef m n k
  have h := (exact_ratio _ _ _).mp hh
  have hg := short_forced hl ho hk hx hy hu hv hb hodd hq ha hd hab h
  have hc := hl.coprime_iff_not_dvd.mpr (show ¬ l ∣ v by
    intro h₀
    have := Nat.le_of_dvd hv h₀
    omega)
  have hw : A * p ^ 2 ≡ B * q ^ 2 [MOD l] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right 2).gcd_eq_one
    calc
      _ = A * (v * p)^2 := by ring
      _ ≡ A * (u * q)^2 [MOD l] := ((hd.of_mul_right _).pow 2).mul_left A
      _ = A * u ^ 2 * q ^ 2 := by ring
      _ ≡ B * v ^ 2 * q ^ 2 [MOD l] := hab.mul_right _
      _ = _ := by ring
  have heq := endpoint_weight hl ho he hk hx hy hg hw h
  exact hne (Nat.ModEq.cancel_left_of_coprime (hl.coprime_iff_not_dvd.mpr ha).gcd_eq_one
    (hab.trans (heq.symm.mul_right _)))

end Erdos677.Ray
