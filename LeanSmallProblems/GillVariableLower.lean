module

public import LeanSmallProblems.GillBoundary
public import LeanSmallProblems.GillGrowth

/-! A lower bound uniform in the gap, including the bounded transition region. -/
@[expose] public section
noncomputable section
namespace Gill.Variable
open Real Filter List
variable {u : ℝ} {k : ℕ}

def shape (u : ℝ) := log (exp 1 + u) ^ 2 / log (log (exp (exp 1) + u))

theorem logs (hu : 0 ≤ u) : 1 ≤ log (exp 1 + u) ∧
    1 ≤ log (log (exp (exp 1) + u)) := by
  constructor
  · simpa using log_le_log (exp_pos 1) (le_add_of_nonneg_right hu)
  · have h := log_le_log (exp_pos (exp 1)) (le_add_of_nonneg_right hu)
    rw [log_exp] at h
    simpa using log_le_log (exp_pos 1) h

private theorem large :
    ∀ᶠ u : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ L : Multiset ℕ,
      L.sum ≤ 2 * k → 0 < L.lcm → u ≤ 100000 * (k : ℝ) ^ 7 * L.lcm →
      shape u ≤ 10752 * k := by
  filter_upwards [eventually_ge_atTop (exp 1), eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4 * log 100000)),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound
      (show 0 < (1/56 : ℝ) by norm_num))] with u eu pu hx hc hl ho
  intro k pk L size hp top
  let x := log u
  have up : 0 < u := by linarith
  have xp : 0 < x := by unfold x; linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast pk
  change 1 ≤ log x at hl
  change ‖log x‖ ≤ _ * ‖x‖ at ho
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log x), Real.norm_of_nonneg xp.le] at ho
  have core : x ^ 2 ≤ 2688 * k * log x := by
    by_cases small : (k : ℝ) ≤ x ^ 2
    · have ld : x / 4 ≤ log L.lcm := by
        have kl := log_le_log (by positivity) small
        have h := log_le_log up top
        rw [log_pow] at kl
        rw [log_mul (by positivity) (by positivity), log_mul (by positivity)
          (by positivity), log_pow] at h
        norm_num at kl h
        change 4 * log 100000 ≤ x at hc
        change x ≤ _ at h
        linarith
      have hy : 0 ≤ x / 56 := by positivity
      have cut := Growth.lcm_cutoff L (x / 56) hy (2 * k) (by omega) size hp
      push_cast at cut
      have h3 : 2 * (k : ℝ) ≤ x^3 := by
        nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
      have hlog := log_le_log (by positivity) h3
      rw [log_pow] at hlog
      norm_num at hlog
      linarith [mul_le_mul_of_nonneg_left ld hy, mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg (α := ℝ) k)]
    · nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  have lu : log (exp 1 + u) ≤ 2*x := by
    have h := log_le_log (by positivity) (show exp 1 + u ≤ u^2 by nlinarith)
    rw [log_pow] at h
    simpa [x] using h
  have comp : log x ≤ log (log (exp (exp 1) + u)) :=
    log_le_log xp (log_le_log up (le_add_of_nonneg_left (exp_pos _).le))
  unfold shape
  rw [div_le_iff₀ (by linarith : 0 < log (log (exp (exp 1) + u)))]
  have low : 0 ≤ log (exp 1 + u) := by linarith [(logs up.le).1]
  linarith [pow_le_pow_left₀ low lu 2, mul_le_mul_of_nonneg_left comp
    (Nat.cast_nonneg (α := ℝ) k)]

/-- A single absolute constant works for all alphabets, lengths and gaps. -/
theorem lower :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Type} {a b : A}, a ≠ b → ∀ (n : ℕ) (δ : ℝ),
      0 ≤ δ → ∀ hd : δ < 1,
        shape (n * sqrt δ) ≤ C * (states (replicate n a ++ replicate n b) δ hd : ℝ) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 large
  let C := max 10752 (log (exp 1 + R) ^ 2)
  have big : 10752 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,?_⟩
  intro A a b ab n δ hd hu
  let k := states (replicate n a ++ replicate n b) δ hu
  have h : Can k (replicate n a ++ replicate n b) δ := (states_exact _ hu).1
  have pk : 0 < k := Nat.pos_of_ne_zero fun e => no_zero (e ▸ h)
  obtain ⟨L,sz,hp,le⟩ := Power.boundary ab hd hu h
  let u := (n : ℝ) * sqrt δ
  have pu : 0 ≤ u := by unfold u; positivity
  change shape u ≤ C * k
  by_cases h : R ≤ u
  · exact (hR u h k pk L sz hp le).trans (mul_le_mul_of_nonneg_right big (by positivity))
  obtain ⟨p,q⟩ := logs pu
  have mono := log_le_log (by positivity) (add_le_add_right (le_of_not_ge h) (exp 1))
  calc
    shape u ≤ log (exp 1 + u) ^ 2 := div_le_self (sq_nonneg _) q
    _ ≤ log (exp 1 + R) ^ 2 := pow_le_pow_left₀ (by linarith) mono _
    _ ≤ C := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right (by linarith) (by exact_mod_cast pk)

end Gill.Variable
