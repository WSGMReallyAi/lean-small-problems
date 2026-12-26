module

public import LeanSmallProblems.Erdos677.RayLower
public import LeanSmallProblems.Erdos677.RayDigit

/-!
# 中心尺度与周期系数共用同一个最小公倍数

周期系数 A、B 的乘积和 gcd(g,L*) 同时占用 L_k 的素数幂。
上界保留 1 + k % 2，偶数长度无需额外的二因子。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {m n k p q g f : ℕ}

theorem offset_dvd_length (k : ℕ) : offsetLcm k ∣ Nat.lcmUpto k := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨_, _⟩ := mem_Ioc.mp hi
  exact Cross.upto (by omega) (by omega)

private theorem center_step (hm : n ≤ m) (hx : center m k = p * g)
    (hy : center n k = q * g) : g ∣ (1 + k % 2) * (m - n) := by
  have h₁ : g ∣ center m k := hx ▸ dvd_mul_left _ _
  have h₂ : g ∣ center n k := hy ▸ dvd_mul_left _ _
  have hz : g ∣ 2 * (m - n) := by
    rw [show 2 * (m - n) = center m k - center n k by unfold center; omega]
    exact Nat.dvd_sub h₁ h₂
  have h := h₁.mul_right (m - n)
  have hr : center m k * (m - n) =
      (1 + k % 2) * (m - n) + (m + k / 2) * (2 * (m - n)) := by
    rw [show center m k = 1 + k % 2 + (m + k / 2) * 2 by unfold center; omega]
    ring
  rw [hr] at h
  exact (Nat.dvd_add_iff_left (hz.mul_left (m + k / 2))).mpr h

/-- 只要 g 整除 f 倍的间距，就能扣除已被周期系数占用的素数幂。 -/
theorem budget_share (hk : 0 < k) (hm : n < m) (hd : g ∣ f * (m - n)) :
    coef n m k * coef m n k * g.gcd (offsetLcm k) ∣ f * Nat.lcmUpto k := by
  let L := Nat.lcmUpto k
  let T := cover k (m - n) (m + n + k + 1)
  have ht : m - n ∣ T :=
    (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  have h₁ : g.gcd (offsetLcm k) ∣ f * L.gcd T := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd
      ((Nat.gcd_dvd_right _ _).trans ((offset_dvd_length k).trans (dvd_mul_left _ _)))
      ((Nat.gcd_dvd_left _ _).trans (hd.trans (Nat.mul_dvd_mul_left _ ht)))
  have h₂ : coef n m k * coef m n k ∣ L / L.gcd T :=
    Period.squeeze (by omega : m = n + (m - n)) rfl (by omega) hk
  have h := Nat.mul_dvd_mul h₂ h₁
  rwa [mul_left_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h

theorem budget_residual (hk : 0 < k) (hm : n < m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (coef n m k * coef m n k * g) ^ 2 ∣
      ((1 + k % 2) * Nat.lcmUpto k) ^ 2 * residual k (coef n m k) (coef m n k) p q := by
  have h := budget_share hk hm (center_step hm.le hx hy)
  have hr := (reduced_mod hx hy he).dvd'
  have hd := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h 2) hr
  have hh : g.gcd (offsetLcm k) * reducedScale g k = g :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rwa [← mul_pow, mul_assoc, hh] at hd

theorem budget_residual_twice (hk : 0 < k) (hm : n < m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (coef n m k * coef m n k * g) ^ 2 ∣
      (2 * Nat.lcmUpto k) ^ 2 * residual k (coef n m k) (coef m n k) p q := by
  have ht : 1 + k % 2 ∣ 2 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, add_zero]
      exact one_dvd _
    · rw [h]
  exact (budget_residual hk hm he hx hy).trans
    (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_right ht _) 2) _)

/-- 真实碰撞在从 0 到 k 的每个幂次上都有严格正差。 -/
theorem budget_power_gap (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) {t : ℕ} (ht : t ≤ k) :
    coef n m k * p ^ t < coef m n k * q ^ t := by
  have ha : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hh := leading ha (true_cross hk (by omega : n < m) (coef_pos n m k)
    ((exact_ratio m n k).mp he) hx hy)
  rw [← pow_mul, ← pow_mul, mul_comm 2 k, pow_mul, pow_mul, ← mul_pow, ← mul_pow] at hh
  have hw := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hn : ∀ a b : ℕ, a * b ^ k = a * b ^ t * b ^ (k - t) := by
    intro a b
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
  rw [hn, hn] at hw
  by_contra! hu
  exact hw.not_ge (Nat.mul_le_mul hu (Nat.pow_le_pow_left ha _))

/-- 联合周期、尺度上界，偶数长度时首因子恰为 1。 -/
theorem budget_upper (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (coef n m k * coef m n k * g) ^ 2 ≤
      ((1 + k % 2) * Nat.lcmUpto k) ^ 2 * ((coef m n k - coef n m k) * q ^ (k % 2)) := by
  have hd := budget_residual (by omega) (by omega) he hx hy
  have hp : 0 < residual k (coef n m k) (coef m n k) p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm he hx hy (by omega))
  have hl := Nat.lcmUpto_pos k
  apply (Nat.le_of_dvd (by positivity) hd).trans
  apply Nat.mul_le_mul_left
  have ha : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  rw [Nat.sub_mul]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) _

theorem budget_upper_twice (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (coef n m k * coef m n k * g) ^ 2 ≤
      (2 * Nat.lcmUpto k) ^ 2 * ((coef m n k - coef n m k) * q ^ (k % 2)) :=
  (budget_upper hk hm he hx hy).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) 2))

/-- 同时保留偏移最小公倍数与周期系数的信息。 -/
def budgetCore (k A B : ℕ) :=
  (offsetLcm k).gcd (((1 + k % 2) * Nat.lcmUpto k) / (A * B))

theorem budget_core_share (hk : 0 < k) (hm : n < m)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    g.gcd (offsetLcm k) ∣ budgetCore k (coef n m k) (coef m n k) := by
  have hs := budget_share hk hm (center_step hm.le hx hy)
  apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
  apply (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans hs)).mpr
  exact hs

theorem budget_core_residual (hk : 0 < k) (hm : n < m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    g ^ 2 ∣ budgetCore k (coef n m k) (coef m n k) ^ 2 *
      residual k (coef n m k) (coef m n k) p q := by
  have h := budget_core_share hk hm hx hy
  have hr := (reduced_mod hx hy he).dvd'
  have hd := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h 2) hr
  have hh : g.gcd (offsetLcm k) * reducedScale g k = g :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rwa [← mul_pow, hh] at hd

theorem budget_core_upper (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    g ^ 2 ≤ budgetCore k (coef n m k) (coef m n k) ^ 2 *
      ((coef m n k - coef n m k) * q ^ (k % 2)) := by
  have hd := budget_core_residual (by omega) (by omega) he hx hy
  have hp : 0 < residual k (coef n m k) (coef m n k) p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm he hx hy (by omega))
  have hl : 0 < budgetCore k (coef n m k) (coef m n k) :=
    Nat.gcd_pos_of_pos_left _ (offsetLcm_pos k)
  apply (Nat.le_of_dvd (by positivity) hd).trans
  apply Nat.mul_le_mul_left
  have ha : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  rw [Nat.sub_mul]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) _

private theorem weighted_lower (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) {R S : ℕ} (hr : 0 < R)
    (hu : (R * g) ^ 2 ≤ S ^ 2 * ((coef m n k - coef n m k) * q ^ (k % 2))) :
    let A := coef n m k
    let B := coef m n k
    let r := slope k A B
    ↑((k ^ 2 - 1) * R ^ 2 : ℕ) <
      ↑(3 * k * B * S ^ 2 * q ^ (k % 2) * q : ℕ) * (r * q - p) := by
  intro A B r
  have hb := coef_pos m n k
  have hh := Period.strict (by omega) hm he
  have hz : (0 : ℝ) < (coef m n k : ℝ) - coef n m k := sub_pos.mpr (by exact_mod_cast hh)
  have hw := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast [Nat.cast_sub hh.le] at hw
  have hp : 0 < r * q - p := by
    apply pos_of_mul_pos_left _ (Nat.cast_nonneg g)
    have hl := (center_approx hk hm he).1
    rw [hx, hy, Nat.cast_mul, Nat.cast_mul] at hl
    rw [sub_mul, mul_assoc]
    exact hl
  have h := raw_lower hk hm he
  rw [hx, hy, Nat.cast_mul, Nat.cast_mul] at h
  have ht := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (3 : ℝ) * k * coef m n k * q * (r * q - p) by positivity)
  have hs := mul_lt_mul_of_pos_right h
    (show 0 < (R : ℝ) ^ 2 by positivity)
  apply lt_of_mul_lt_mul_left _ hz.le
  push_cast
  unfold r A B at ht ⊢
  linarith only [ht, hs]

/-- 逼近误差的分子增加 (AB)²，分母用长度最小公倍数代替偏移最小公倍数。 -/
theorem budget_lower (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    let r := slope k A B
    ↑((k ^ 2 - 1) * (A * B) ^ 2 : ℕ) <
      ↑(3 * k * B * ((1 + k % 2) * Nat.lcmUpto k) ^ 2 * q ^ (k % 2) * q : ℕ) *
      (r * q - p) :=
  weighted_lower hk hm he hx hy (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _))
    (budget_upper hk hm he hx hy)

/-- 与原先只用偏移最小公倍数的下界相比，约分母换成共用的最大公因数。 -/
theorem budget_core_lower (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    let r := slope k A B
    ↑(k ^ 2 - 1 : ℕ) <
      ↑(3 * k * B * budgetCore k A B ^ 2 * q ^ (k % 2) * q : ℕ) * (r * q - p) := by
  have h := budget_core_upper hk hm he hx hy
  simpa only [one_pow, mul_one] using weighted_lower hk hm he hx hy Nat.one_pos
    (S := budgetCore k (coef n m k) (coef m n k)) (by rwa [one_mul])

/-- 全部系数差的公因数。减去首项乘 q² 后，第二项给出 α(p²−q²)。 -/
def budgetContent (k A B p q : ℕ) :=
  (residual k A B p q).gcd (A * p ^ (k % 2) * (p ^ 2 - q ^ 2))

private lemma centered_content {a b H : ℕ} (hp : q ≤ p) (hab : a < b)
    (he : centeredProduct k g p * a = centeredProduct k g q * b)
    (hh : H ∣ a * (p ^ 2 - q ^ 2)) (hd : H ∣ b - a) :
    reducedScale g k ^ 2 ∣ (b - a) / H := by
  have hH := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hab)
  let W := reducedScale g k ^ 2
  have hm : centeredProduct k g q ≡ centeredProduct k g p
      [ZMOD ↑((p ^ 2 - q ^ 2) * W : ℕ)] := by
    apply Int.ModEq.prod
    intro i _
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((offsetQuot k i : ℤ) ^ 2), ?_⟩
    unfold W
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left hp 2)]
    ring
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hm
  obtain ⟨l, hl⟩ := hh
  have hc : centeredProduct k g q * (↑((b - a) / H : ℕ) : ℤ) =
      (W : ℤ) * (l * u) := by
    apply mul_left_cancel₀ (show (H : ℤ) ≠ 0 by positivity)
    rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hd, Nat.cast_sub hab.le]
    have hl' := congrArg (Nat.cast : ℕ → ℤ) hl
    rw [Nat.cast_mul, Nat.cast_mul] at hl'
    rw [Nat.cast_mul] at hu
    linarith only [he, congrArg (· * (a : ℤ)) hu, congrArg (· * ((W : ℤ) * u)) hl']
  have hr : (W : ℤ) ∣ (↑((b - a) / H : ℕ) : ℤ) :=
    (centered_coprime k g q).dvd_of_dvd_mul_left ⟨_, hc⟩
  exact_mod_cast hr

/-- 首项与二次项的共同因子可以整个约掉，不要求它与尺度互素。 -/
theorem budget_content_dvd (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    reducedScale g k ^ 2 ∣ residual k A B p q / budgetContent k A B p q := by
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hh := centered_pairs hx hy (paired_from_product hx hy ((exact_ratio m n k).mp he))
  exact centered_content hp (budget_power_gap hk hm he hx hy (by omega)) hh
    (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem budget_content_core (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    g ^ 2 ∣ budgetCore k A B ^ 2 * (residual k A B p q / budgetContent k A B p q) := by
  have h := budget_core_share (by omega) (by omega) hx hy
  have hd := Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h 2) (budget_content_dvd hk hm he hx hy)
  have hh : g.gcd (offsetLcm k) * reducedScale g k = g :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rwa [← mul_pow, hh] at hd

end Erdos677.Ray
