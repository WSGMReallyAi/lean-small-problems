module

public import LeanSmallProblems.GillLandau
public import Mathlib.NumberTheory.Chebyshev

/-!
# The lower estimate for fixed-gap recognition of two runs

Split the cycle lengths at a small multiple of log n. Chebyshev's
estimate for log lcm(1,...,m) handles all the short cycles at once.
-/

@[expose] public section
noncomputable section
namespace Gill.Growth
open Real Filter
variable {A : Type} {a b : A} {δ : ℝ} {k n : ℕ}

private theorem cover (L : Multiset ℕ) (y : ℝ) (hy : 0 ≤ y) (K : ℕ) (hk : 1 ≤ K)
    (size : L.sum ≤ K) (nz : 0 ∉ L) :
    ∃ b : ℕ, L.lcm ∣ b ∧ Nat.lcmUpto ⌊y⌋₊ ∣ b ∧ 0 < b ∧
      y * log b ≤ y * log (Nat.lcmUpto ⌊y⌋₊) + L.sum * log K := by
  have lk : 0 ≤ log K := log_nonneg (by exact_mod_cast hk)
  induction L using Multiset.induction_on with
  | empty => exact ⟨_, by simp, dvd_refl _, Nat.lcmUpto_pos _, by simp⟩
  | @cons m S ih =>
    rw [Multiset.sum_cons] at size ⊢
    simp only [Multiset.mem_cons, not_or] at nz
    obtain ⟨b, hb, hc, bp, h⟩ := ih (by omega) nz.2
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Nat.cast_add, add_mul]
    by_cases hm : (m : ℝ) ≤ y
    · have d : m ∣ Nat.lcmUpto ⌊y⌋₊ :=
        Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hm⟩)
      exact ⟨b, Nat.lcm_dvd (d.trans hc) hb, hc, bp,
        by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) lk]⟩
    · refine ⟨m * b, Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_of_dvd_right hb m),
        dvd_mul_of_dvd_right hc m, Nat.mul_pos (by omega) bp, ?_⟩
      have mp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [Nat.cast_mul, log_mul mp.ne' (by positivity), mul_add]
      have ml : log m ≤ log K := log_le_log mp (by exact_mod_cast (show m ≤ K by omega))
      linarith [mul_le_mul_of_nonneg_left ml hy, mul_le_mul_of_nonneg_right (le_of_not_ge hm) lk]

theorem lcm_cutoff (L : Multiset ℕ) (y : ℝ) (hy : 0 ≤ y) (K : ℕ) (hk : 1 ≤ K)
    (size : L.sum ≤ K) (hp : 0 < L.lcm) :
    y * log L.lcm ≤ 7 * y ^ 2 + K * log K := by
  have nz := mt (Multiset.lcm_eq_zero_iff L).mpr hp.ne'
  obtain ⟨b, hb, _, bp, h⟩ := cover L y hy K hk size nz
  have h₁ := mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast hp) (Nat.cast_le.mpr (Nat.le_of_dvd bp hb))) hy
  have h₂ : log (Nat.lcmUpto ⌊y⌋₊) ≤ 7 * y := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have l : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) ⌊y⌋₊)
    nlinarith [Nat.floor_le hy]
  have lk : 0 ≤ log K := log_nonneg (by exact_mod_cast hk)
  linarith [mul_le_mul_of_nonneg_left h₂ hy, mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr size : (L.sum : ℝ) ≤ K) lk]

private lemma coarse {k d D : ℝ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    2 * (k + d) + 8 * k * (k + d) ^ 2 * (D * k) ^ 2 ≤ (4 + 32 * D ^ 2) * k ^ 5 * d ^ 2 := by
  have big : k + d ≤ 2 * k * d := by nlinarith
  have p : k * d ≤ k ^ 5 * d ^ 2 := by
    have h : k ^ 1 ≤ k ^ 5 := pow_le_pow_right₀ hk (by decide)
    have h' : d ^ 1 ≤ d ^ 2 := pow_le_pow_right₀ hd (by decide)
    rw [pow_one] at h h'
    gcongr
  calc
    _ ≤ 4 * (k ^ 5 * d ^ 2) + 8 * k * (2 * k * d) ^ 2 * (D * k) ^ 2 := by
      apply add_le_add (by linarith)
      gcongr
    _ = _ := by ring

/-- A logarithmic lower estimate on the order of the cycles needed by a small machine. -/
private lemma long_period {x C d k : ℝ} (hc : 0 < C)
    (lc : log C ≤ x / 4) (lx : log x ≤ x / 40) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (small : k ≤ x ^ 2) (h : x ≤ log (C * k ^ 5 * d ^ 2)) :
    x / 4 ≤ log d := by
  have kp : 0 < k := by linarith
  have dp : 0 < d := by linarith
  have kl := log_le_log kp small
  rw [log_pow] at kl
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_pow, log_pow] at h
  norm_num at kl h
  linarith

open List in
theorem lower_uniform (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} {a b : A}, a ≠ b →
      ∀ k, Can k (replicate n a ++ replicate n b) δ →
      (log n) ^ 2 ≤ 2688 * k * log (log n) := by
  let D := 16 / δ ^ 2
  let C := 4 + 32 * D ^ 2
  have dpos : 0 < D := by unfold D; positivity
  have cpos : 0 < C := by unfold C; positivity
  have tend : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, tend.eventually (eventually_ge_atTop 2),
      tend.eventually (eventually_ge_atTop (4 * log C)),
      tend.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
      tend.eventually (isLittleO_log_id_atTop.bound (show 0 < (1 / 40 : ℝ) by norm_num))]
      with n hn hx hc hl ho
  let x := log n
  change ‖log x‖ ≤ _ * ‖x‖ at ho
  rw [Real.norm_of_nonneg (show 0 ≤ log x by linarith), Real.norm_of_nonneg
    (show 0 ≤ x by linarith)] at ho
  intro A a b ab k h
  have pk : 0 < k := Nat.pos_of_ne_zero fun e => no_zero (e ▸ h)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast pk
  change x ^ 2 ≤ 2688 * k * log x
  by_cases small : (k : ℝ) ≤ x ^ 2
  · have scale : 3 * (k : ℝ) + 1 ≤ D * k * (δ / 2) ^ 2 := by
      have : D * k * (δ / 2) ^ 2 = 4 * k := by unfold D; field_simp; ring
      linarith
    obtain ⟨L, size, hp, top⟩ := landau ab hd (by positivity : 0 < D * k) scale h
    have lp : (1 : ℝ) ≤ L.lcm := by exact_mod_cast hp
    have ld := long_period cpos (by linarith) (by linarith) hk lp small
      (log_le_log (by positivity : 0 < (n : ℝ)) (top.trans (coarse (D := D) hk lp)))
    have hy : 0 ≤ x / 56 := by linarith
    have cut := lcm_cutoff L (x / 56) hy (2 * k) (by omega) size hp
    push_cast at cut
    have h3 : 2 * (k : ℝ) ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
    have hlog := log_le_log (by positivity) h3
    rw [log_pow] at hlog
    norm_num at hlog
    linarith [mul_le_mul_of_nonneg_left ld hy, mul_le_mul_of_nonneg_left hlog
      (Nat.cast_nonneg (α := ℝ) k)]
  · nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

open List in
theorem lower (ab : a ≠ b) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Can k (replicate n a ++ replicate n b) δ →
      (log n) ^ 2 ≤ 2688 * k * log (log n) := by
  filter_upwards [lower_uniform hd] with n h
  exact h ab

end Gill.Growth
