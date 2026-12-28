module

public import LeanSmallProblems.Erdos677.Packets

/-!
# 周期方向的次数与任意有界次数的近似方向

只需单向整除。周期系数可以未约分。先以范数和赋值排除近似方向恰为
周期方向的例外，再估计把方向误差送到幂次误差的代价。
-/

@[expose] public section
namespace Erdos677.PeakSlope
open Module
variable {a b k m n r p : ℕ} {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

theorem witness (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k) :
    ∃ p : ℕ, p.Prime ∧ a.factorization p < b.factorization p ∧
      b.factorization p ≤ Nat.log 2 k := by
  have hx : ¬ b.factorization ≤ a.factorization := by
    rw [Nat.factorization_le_iff_dvd (ha.trans hb).ne' ha.ne']
    exact fun h ↦ hb.not_ge (Nat.le_of_dvd ha h)
  obtain ⟨p,hp⟩ := not_forall.mp (show ¬ ∀ p, b.factorization p ≤ a.factorization p from hx)
  have hpr : p.Prime := by
    by_contra hn
    exact hp (by simp [Nat.factorization_eq_zero_of_not_prime _ hn])
  have he := (Nat.factorization_le_iff_dvd (ha.trans hb).ne' (Nat.lcmUpto_ne_zero k)).mpr hd
  refine ⟨p,hpr,lt_of_not_ge hp,(he p).trans ?_⟩
  rw [Nat.factorization_lcmUpto k hpr]
  exact Nat.log_anti_left (by decide) hpr.two_le

theorem norm_order {x : E} (ha : 0 < a) (hb : 0 < b) (hp : p.Prime)
    (he : (a : E) * x ^ k = (b : E)) :
    (k : ℤ) * padicValRat p (Algebra.norm ℚ x) =
      (finrank ℚ E : ℤ) * ((b.factorization p : ℤ) - (a.factorization p : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := congrArg (Algebra.norm ℚ) he
  rw [map_mul, map_pow, Algebra.norm_natCast, Algebra.norm_natCast] at h
  have ht : (Algebra.norm ℚ x) ^ k ≠ 0 := by
    intro ht
    rw [ht, mul_zero] at h
    exact (show (b : ℚ) ^ finrank ℚ E ≠ 0 by positivity) h.symm
  have hv := congrArg (padicValRat p) h
  rw [padicValRat.mul (by positivity) ht, padicValRat.pow, padicValRat.pow,
    padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
    ← Nat.factorization_def a hp, ← Nat.factorization_def b hp] at hv
  rw [mul_sub]
  omega

theorem degree {x : E} (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (he : (a : E) * x ^ k = (b : E)) :
    k ≤ finrank ℚ E * Nat.log 2 k := by
  obtain ⟨p,hp,hv,hu⟩ := witness ha hb hd
  have hn := norm_order ha (ha.trans hb) hp he
  have hs : 0 < (finrank ℚ E : ℤ) * ((b.factorization p : ℤ) - (a.factorization p : ℤ)) :=
    mul_pos (by exact_mod_cast (finrank_pos (R := ℚ) (M := E))) (by omega)
  have hl : 1 ≤ padicValRat p (Algebra.norm ℚ x) := by
    by_contra! h
    have hle := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k)
      (by omega : padicValRat p (Algebra.norm ℚ x) ≤ 0)
    omega
  have hi : (k : ℤ) ≤ (finrank ℚ E : ℤ) * Nat.log 2 k := by
    calc
      _ ≤ k * padicValRat p (Algebra.norm ℚ x) := le_mul_of_one_le_right (by positivity) hl
      _ = _ := hn
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  exact_mod_cast hi

theorem separate (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hk : 0 < k) (hm : n + k ≤ m) (hr : k ≤ r)
    (hd : lcmInterval m r ∣ lcmInterval n k) (hdim : finrank ℚ E * Nat.log 2 k < k) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ∣ Nat.lcmUpto k ∧
      prodI m k * a = prodI n k * b ∧ ∀ x : E, (a : E) * x ^ k ≠ (b : E) := by
  obtain ⟨a,b,ha,hb,hc,he⟩ := Packets.small_ratio hk hm hr hd
  exact ⟨a,b,ha,hb,hc,he,fun _ hf ↦ hdim.not_ge (degree ha hb hc hf)⟩


/-- 所有实际区间均给出一条在无穷处误差有界的实方向。 -/
theorem direction (hk : 0 < k) (ha : 0 < a) (hb : a < b) (hd : b ∣ Nat.lcmUpto k)
    (he : prodI m k * a = prodI n k * b) :
    ∃ y : ℝ, 1 ≤ y ∧ y ≤ 4 ∧ (a : ℝ) * y ^ k = b ∧
      |(m : ℝ) - y * n| ≤ 4 * k := by
  have hp : 0 < (a : ℝ) := by positivity
  have hb' : 0 < b := ha.trans hb
  let y := ((b : ℝ) / a) ^ ((k : ℝ)⁻¹)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : (a : ℝ) * y ^ k = b := by
    unfold y
    rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', mul_div_cancel₀ _ hp.ne']
  have hlo : 1 ≤ y := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hy hk.ne'
    rw [one_pow] at hh
    have h' := mul_lt_mul_of_pos_left hh hp
    rw [hy', mul_one] at h'
    exact hb.not_ge (by exact_mod_cast h'.le)
  have hhi : y ≤ 4 := by
    have hb₀ := (Nat.le_of_dvd (Nat.lcmUpto_pos k) hd).trans (lcmUpto_le_four_pow k)
    have hu : y ^ k ≤ (4 : ℝ) ^ k := by
      calc
        _ ≤ a * y ^ k := le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha)
        _ = (b : ℝ) := hy'
        _ ≤ _ := by exact_mod_cast hb₀
    exact le_of_not_gt fun h ↦ hu.not_gt (pow_lt_pow_left₀ h (by norm_num) hk.ne')
  have hx : (prodI m k : ℝ) = (prodI n k : ℝ) * y ^ k := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc, mul_comm (y ^ k), hy']
    exact_mod_cast he
  refine ⟨y,hlo,hhi,hy',abs_le.mpr ⟨?_,?_⟩⟩
  · have hv : (y * n) ^ k ≤ ((m : ℝ) + k) ^ k := by
      calc
        _ = (n : ℝ) ^ k * y ^ k := by rw [mul_pow, mul_comm]
        _ ≤ (prodI n k : ℝ) * y ^ k := by
          gcongr
          exact_mod_cast ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans (pow_le_prodI n k))
        _ = (prodI m k : ℝ) := hx.symm
        _ ≤ _ := by exact_mod_cast prodI_le_pow m k
    have h : y * n ≤ (m : ℝ) + k := le_of_not_gt fun h ↦ hv.not_gt
      (pow_lt_pow_left₀ h (by positivity) hk.ne')
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hv : (m : ℝ) ^ k ≤ (y * (n + (k : ℝ))) ^ k := by
      calc
        _ ≤ (prodI m k : ℝ) := by
          exact_mod_cast ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans (pow_le_prodI m k))
        _ = (prodI n k : ℝ) * y ^ k := hx
        _ ≤ _ := by
          rw [mul_pow, mul_comm (y ^ k)]
          gcongr
          exact_mod_cast prodI_le_pow n k
    have h : (m : ℝ) ≤ y * (n + (k : ℝ)) := le_of_not_gt fun h ↦ hv.not_gt
      (pow_lt_pow_left₀ h (by positivity) hk.ne')
    linarith [mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg (α := ℝ) k)]

theorem amplify {x y : ℂ} (hx : ‖x‖ ≤ 5) (hy : ‖y‖ ≤ 5) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ 10 ^ k * ‖x - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy' : ‖y ^ k‖ ≤ (10 : ℝ) ^ k := by
      rw [norm_pow]
      gcongr
      linarith
    calc
      _ = ‖x * (x ^ k - y ^ k) + (x - y) * y ^ k‖ := by congr 1; ring
      _ ≤ ‖x‖ * ‖x ^ k - y ^ k‖ + ‖x - y‖ * ‖y ^ k‖ := by
        simpa only [norm_mul] using norm_add_le (x * (x ^ k - y ^ k)) ((x - y) * y ^ k)
      _ ≤ 5 * (10 ^ k * ‖x - y‖) + ‖x - y‖ * 10 ^ k := by gcongr
      _ ≤ _ := by rw [pow_succ]; nlinarith [show 0 ≤ 10 ^ k * ‖x - y‖ by positivity]

/-- 外部估计要用的幂次读数，只需计算到一次相对误差。 -/
theorem read_bound {x y : ℂ} (hx : ‖x‖ ≤ 5) (hy : ‖y‖ ≤ 5)
    (h : a < b) (he : (a : ℂ) * y ^ k = b) :
    ‖(a : ℂ) * x ^ k / b - 1‖ ≤ 10 ^ k * ‖x - y‖ := by
  have h₀ : 0 < b := by omega
  rw [div_sub_one (by exact_mod_cast h₀.ne' : (b : ℂ) ≠ 0), norm_div,
    show (a : ℂ) * x ^ k - b = (a : ℂ) * (x ^ k - y ^ k) by rw [mul_sub, he],
    norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < b)).mpr
  rw [mul_comm (a : ℝ)]
  exact mul_le_mul (amplify hx hy k) (by exact_mod_cast h.le) (by positivity) (by positivity)

end Erdos677.PeakSlope
