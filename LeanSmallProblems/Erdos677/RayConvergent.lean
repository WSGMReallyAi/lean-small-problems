module

public import LeanSmallProblems.Erdos677.RayCount

/-!
# 两个中心比例的连分数限制

以未约分的分子和分母估计误差。约分时获得公因数的平方。
两个实数分别为原始系数比的 k 次根及其平方，两个逼近来自同一对起点。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {m n k A B U V : ℕ}

/-- 系数比的 2/k 次幂。 -/
noncomputable def ratioSq (k A B : ℕ) : ℝ :=
  ((B : ℝ) ^ 2 / A ^ 2) ^ (k : ℝ)⁻¹

private lemma ratio_pow (hk : 0 < k) (ha : 0 < A) :
    ratioSq k A B ^ k * (A : ℝ) ^ 2 = (B : ℝ) ^ 2 := by
  unfold ratioSq
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', div_mul_cancel₀ _ (by positivity)]

private lemma upper_ratio (hk : 0 < k) (ha : 0 < A)
    (h : B ^ 2 * U ^ k ≤ A ^ 2 * V ^ k) :
    ratioSq k A B * U ≤ (V : ℝ) := by
  have hr : 0 ≤ ratioSq k A B := by unfold ratioSq; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  apply le_of_mul_le_mul_left _ (show 0 < (A : ℝ) ^ 2 by positivity)
  rw [mul_pow, ← mul_assoc, mul_comm ((A : ℝ) ^ 2) (ratioSq k A B ^ k), ratio_pow hk ha]
  exact_mod_cast h

private lemma lower_ratio (hk : 0 < k) (ha : 0 < A)
    (h : A ^ 2 * U ^ k < B ^ 2 * V ^ k) :
    (U : ℝ) < ratioSq k A B * V := by
  have hr : 0 ≤ ratioSq k A B := by unfold ratioSq; positivity
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (A : ℝ) ^ 2 by positivity)
  rw [mul_pow, ← mul_assoc, mul_comm ((A : ℝ) ^ 2) (ratioSq k A B ^ k), ratio_pow hk ha]
  exact_mod_cast h

private lemma top_ratio (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    ratioSq k (coef n m k) (coef m n k) ≤ 16 := by
  have h := (collision_bounds hk hm he).1
  rw [mul_comm] at h
  have h' := upper_ratio (U := 1) (V := 16) hk (coef_pos n m k)
    (B := coef m n k) (by simpa using h)
  simpa using h'

/-- F 为三倍的原始平方下界，K 为半宽的平方，C 为三倍的平均平方偏移。 -/
private lemma adjusted_error {K C F W l : ℝ}
    (hK : 0 ≤ K) (hc : K ≤ C) (hu : C ≤ 3 * K)
    (hf : 0 < F) (hl : l ≤ 16)
    (h : l * ((F + 3 * K) * F) ≤ (F + 3 * K) * F + W * (F + C)) :
    ((l - 1) * (F + 3 * K - C) - W) * (F + 3 * K - C) ≤ 60 * K ^ 2 := by
  have hp : 0 ≤ F + 3 * K - C := by linarith
  have h₁ : ((l - 1) * (F + 3 * K - C) - W) * (F + C) ≤
      15 * (C * (3 * K - C)) := by
    linarith only [h, mul_le_mul_of_nonneg_right hl
      (mul_nonneg (hK.trans hc) (sub_nonneg.mpr hu))]
  have h₂ : C * (3 * K - C) ≤ 4 * K ^ 2 := by
    nlinarith [sq_nonneg (2 * C - 3 * K)]
  have h₃ : (3 * K - C) ^ 2 ≤ 4 * K ^ 2 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hu) (show 3 * K - C ≤ 2 * K by linarith) 2]
  apply le_of_mul_le_mul_right _ (show 0 < F + C by linarith)
  linarith only [mul_le_mul_of_nonneg_right h₁ hp, mul_le_mul_of_nonneg_right h₂ hf.le,
    mul_le_mul_of_nonneg_right h₃ (hK.trans hc)]

private lemma chord_real (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    let l := ratioSq k (coef n m k) (coef m n k)
    let K := ((k : ℝ) - 1) ^ 2
    let C := (k : ℝ) ^ 2 - 1
    let x := (center m k : ℝ)
    let y := (center n k : ℝ)
    let F := 3 * (y ^ 2 - K)
    (0 < F) ∧ (y ≤ x) ∧ (0 < l * (3 * y ^ 2 - C) - (3 * x ^ 2 - C)) ∧
      l * ((F + 3 * K) * F) ≤ (F + 3 * K) * F + 3 * (x ^ 2 - y ^ 2) * (F + C) := by
  intro l K C x y F
  have hk' : 0 < k := by omega
  have h := (exact_ratio m n k).mp he
  have ha := coef_pos n m k
  have hp := lower_ratio hk' ha (past hk (by omega) ha h)
  have hb := upper_ratio hk' ha (chord_upper hk' (by omega) h)
  have hn : (k - 1) ^ 2 < center n k ^ 2 :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr (by unfold center; omega)
  have hn' : k ^ 2 ≤ center n k ^ 2 :=
    Nat.pow_le_pow_left (by unfold center; omega) 2
  have hn₀ : center n k ≤ center m k := by unfold center; omega
  have hm' := Nat.pow_le_pow_left hn₀ 2
  have ht : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk'
  have hk₁ : 1 ≤ k := by omega
  have hw : (((k - 1 : ℕ) : ℝ)) ^ 2 < (center n k : ℝ) ^ 2 := by exact_mod_cast hn
  rw [Nat.cast_sub hk₁, Nat.cast_one] at hw
  unfold floorSq at hb
  push_cast [Nat.cast_sub hn.le, Nat.cast_sub hm', Nat.cast_sub ht, Nat.cast_sub hk₁] at hb
  unfold adj at hp
  push_cast [Nat.cast_sub (show k ^ 2 - 1 ≤ 3 * center n k ^ 2 by omega),
    Nat.cast_sub (show k ^ 2 - 1 ≤ 3 * center m k ^ 2 by omega), Nat.cast_sub ht] at hp
  refine ⟨mul_pos (by norm_num) (sub_pos.mpr hw), by unfold x y; exact_mod_cast hn₀,
    sub_pos.mpr hp, ?_⟩
  unfold F x y K C l
  linarith only [hb]

private lemma k_range (hk : 3 ≤ k) :
    ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 2 - 1 ∧ (k : ℝ) ^ 2 - 1 ≤ 3 * ((k : ℝ) - 1) ^ 2 := by
  have hk₀ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h := mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (show 0 ≤ (k : ℝ) - 2 by linarith)
  constructor <;> nlinarith

private lemma adj_cast (hk : 3 ≤ k) (n : ℕ) :
    (adj n k : ℝ) = 3 * (center n k : ℝ) ^ 2 - ((k : ℝ) ^ 2 - 1) := by
  have hu : k ^ 2 ≤ center n k ^ 2 :=
    Nat.pow_le_pow_left (by unfold center; omega) 2
  have ht : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  unfold adj
  rw [Nat.cast_sub (by omega), Nat.cast_sub ht]
  push_cast
  rfl

/-- 修正平方之比的误差，覆盖全部高度。 -/
theorem adjusted_approx (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    let l := ratioSq k (coef n m k) (coef m n k)
    0 < l * adj n k - adj m k ∧
    (l * adj n k - adj m k) * adj n k ≤ 60 * ((k : ℝ) - 1) ^ 4 := by
  intro l
  rw [adj_cast hk, adj_cast hk]
  obtain ⟨hf, _, hp, h⟩ := chord_real hk hm he
  refine ⟨hp, ?_⟩
  have hi := adjusted_error (sq_nonneg _) (k_range hk).1 (k_range hk).2
    hf (top_ratio (by omega) hm he) h
  unfold l
  linarith only [hi]

private lemma plain_error {x y K C r : ℝ}
    (hy : 0 < y) (hxy : y ≤ x) (hr : 0 ≤ r) (ht : r ^ 2 ≤ 16)
    (hk : 0 ≤ K) (hc : K ≤ C) (hu : C ≤ 3 * K)
    (hf : 0 < 3 * (y ^ 2 - K))
    (hp : 0 < r ^ 2 * (3 * y ^ 2 - C) - (3 * x ^ 2 - C))
    (h : r ^ 2 * ((3 * (y ^ 2 - K) + 3 * K) * (3 * (y ^ 2 - K))) ≤
      (3 * (y ^ 2 - K) + 3 * K) * (3 * (y ^ 2 - K)) + 3 * (x ^ 2 - y ^ 2) * (3 * (y ^ 2 - K) + C)) :
    0 < r * y - x ∧ (r * y - x) * y ≤ 3 * K := by
  have hx := hy.trans_le hxy
  have hd : 0 ≤ x ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy.le hxy 2)
  have hy' : 0 < 3 * y ^ 2 - C := by linarith
  have hr' : 1 < r ^ 2 := by
    by_contra! he
    linarith only [hp, hd, mul_le_mul_of_nonneg_right he hy'.le]
  have ht' : r ≤ 4 := by nlinarith
  have hl : 0 < r * y - x := by
    apply sub_pos.mpr
    apply (pow_lt_pow_iff_left₀ hx.le (mul_nonneg hr hy.le) (by decide : 2 ≠ 0)).mp
    linarith only [hp, mul_le_mul_of_nonneg_right hr'.le (hk.trans hc)]
  have ha : (r * y - x) * (r * y + x) ≤ (r ^ 2 - 1) * K := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hy)
    linarith only [h, mul_le_mul_of_nonneg_left hu hd]
  refine ⟨hl, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < r + 1 by linarith)
  linarith only [ha, mul_le_mul_of_nonneg_left hxy hl.le,
    mul_le_mul_of_nonneg_right ht' (mul_nonneg (show 0 ≤ r + 1 by linarith) hk)]

theorem center_approx (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    let r := Real.sqrt (ratioSq k (coef n m k) (coef m n k))
    0 < r * center n k - center m k ∧
    (r * center n k - center m k) * center n k ≤ 3 * ((k : ℝ) - 1) ^ 2 := by
  intro r
  obtain ⟨hf, hxy, hp, h⟩ := chord_real hk hm he
  have hs : r ^ 2 = ratioSq k (coef n m k) (coef m n k) :=
    Real.sq_sqrt (by unfold ratioSq; positivity)
  rw [← hs] at hp h
  exact plain_error (by exact_mod_cast (show 0 < center n k by unfold center; omega))
    hxy (Real.sqrt_nonneg _) (hs.le.trans (top_ratio (by omega) hm he)) (sq_nonneg _)
    (k_range hk).1 (k_range hk).2 hf hp h

/-- 在原分子分母上直接应用勒让德定理，保留公因数的收益。 -/
theorem convergent_of_gap {r : ℝ} (hv : 0 < V) (hp : 0 < r * V - U)
    (h : 2 * ((r * V - U) * V) < (U.gcd V : ℝ) ^ 2) :
    ∃ j, (U : ℚ) / V = r.convergent j := by
  let g := U.gcd V
  let p := U / g
  let q := V / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  have hx : p * g = U := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hy : q * g = V := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hq : 0 < q := Nat.pos_of_mul_pos_right (hy.symm ▸ hv : 0 < q * g)
  have hc : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have hd : ((p : ℚ) / q).den = q := by
    have hd' := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ))
      (by exact_mod_cast hq) (by simpa using hc)
    simpa using hd'
  have he : (U : ℚ) / V = (p : ℚ) / q := by
    rw [← hx, ← hy, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)]
  rw [he]
  apply Real.exists_rat_eq_convergent
  rw [hd, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  change 2 * ((r * V - U) * V) < (g : ℝ) ^ 2 at h
  rw [← hx, ← hy, Nat.cast_mul, Nat.cast_mul] at h hp
  have hu : 0 < r * q - p := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (g : ℝ) by positivity)
    linarith only [hp]
  rw [abs_of_pos (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (sub_pos.mp hu)))]
  rw [← mul_div_cancel_right₀ r (show (q : ℝ) ≠ 0 by positivity), ← sub_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (g : ℝ) ^ 2 by positivity)
  linarith only [mul_lt_mul_of_pos_right h (show 0 < (q : ℝ) by positivity)]

theorem center_convergent (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hg : 6 * (k - 1) ^ 2 < ((center m k).gcd (center n k)) ^ 2) :
    ∃ j, (center m k : ℚ) / center n k =
      (Real.sqrt (ratioSq k (coef n m k) (coef m n k))).convergent j := by
  obtain ⟨hp, h⟩ := center_approx hk hm he
  apply convergent_of_gap (by unfold center; omega) hp
  have hg' : 6 * (((k - 1 : ℕ) : ℝ)) ^ 2 < (((center m k).gcd (center n k) : ℝ)) ^ 2 :=
    by exact_mod_cast hg
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hg'
  linarith only [h, hg']

theorem adjusted_convergent (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hd : 120 * (k - 1) ^ 4 < ((adj m k).gcd (adj n k)) ^ 2) :
    ∃ j, (adj m k : ℚ) / adj n k =
      (ratioSq k (coef n m k) (coef m n k)).convergent j := by
  obtain ⟨hp, h⟩ := adjusted_approx hk hm he
  have hy : 0 < adj n k := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at hp
    have : 0 ≤ (adj m k : ℝ) := by positivity
    linarith
  apply convergent_of_gap hy hp
  have hd' : 120 * (((k - 1 : ℕ) : ℝ)) ^ 4 < (((adj m k).gcd (adj n k) : ℝ)) ^ 2 :=
    by exact_mod_cast hd
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hd'
  linarith only [h, hd']

end Erdos677.Ray
