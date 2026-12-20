module
public import LeanSmallProblems.BlackHoles.RotationAxisPotential

/-! # Screening when the number of fields varies -/
@[expose] public section
noncomputable section
namespace RotationRodScreen
open Filter Topology Real

/-- In a shell, r ≤ 3 in units of the interval length. -/
theorem shell {P T r : ℝ} (hp : 0 ≤ P) (ht : 0 ≤ T)
    (hr : 0 < r) (hr' : r ≤ 3) : P + T ≤ 3 * ((P + 2 * T) / r) := by
  rw [← mul_div_assoc, le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left hr' (add_nonneg hp ht)]

theorem rotation_jump {j c e u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : u ≤ c * √e) (hd : v ≤ c * √e) (ht : w ≤ c * √e)
    (he : 0 ≤ e) (hj : 8 * |j| ≤ w + 4 * u * v) :
    8 * |j| ≤ c * √e + 4 * c ^ 2 * e := by
  have h := mul_le_mul hc hd hv (hu.trans hc)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt he] at h
  linarith

/-- Expected mass in weak projections. The small-ball probability
estimate on the strongly coupled rows is the only probabilistic input. -/
theorem average {ι : Type*} [Fintype ι] (q p b : ι → ℝ) (K δ : ℝ)
    (hp : ∀ i, p i ≤ 1) (hd : 0 ≤ δ)
    (h : ∀ i, K < b i → p i ≤ δ) :
    ∑ i, (q i) ^ 2 * p i ≤ (∑ i, if b i ≤ K then (q i) ^ 2 else 0) +
      δ * ∑ i, (q i) ^ 2 := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact (mul_le_of_le_one_right (sq_nonneg _) (hp i)).trans
      (le_add_of_nonneg_right (by positivity))
  · rename_i hi
    rw [zero_add, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (h i (lt_of_not_ge hi)) (sq_nonneg _)

/-- If the rows are s times an orthonormal basis and all charges carry
equal squared mass, a unit direction misses most of them at high threshold. -/
theorem orthogonal {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (s b : ℝ) (hb : 0 ≤ b) (hv : ∑ i, (v i) ^ 2 ≤ 1) :
    (Fintype.card ι : ℝ) * b ^ 2 ≤
      (∑ i, if |s * v i| < b then b ^ 2 else 0) + s ^ 2 := by
  classical
  calc
    _ = ∑ _i : ι, b ^ 2 := by simp
    _ ≤ ∑ i, ((if |s * v i| < b then b ^ 2 else 0) + s ^ 2 * (v i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rename_i hi
        rw [zero_add, ← mul_pow, ← sq_abs (s * v i)]
        exact pow_le_pow_left₀ hb (le_of_not_gt hi) 2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) hv)

theorem screen_trial {m C b q j : ℝ} (hb : 1 ≤ b)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (hj : 0 ≤ j)
    (h : m ≤ C / b + 2 * q + 4 * j) :
    m ≤ (C + 4) * (1 / b + q + j) := by
  have hb' : 0 < b := by linarith
  rw [show (C + 4) * (1 / b + q + j) = C / b + 4 / b + C * q + 4 * q + C * j + 4 * j by ring]
  linarith [show 0 < 4 / b by positivity, mul_nonneg hc hq, mul_nonneg hc hj]

/-- The mass, area and energy have the same zero-excess limit
once the converse shell estimate is available. -/
theorem equivalence {m L M : ℕ → ℝ}
    (hm : ∀ n, 0 ≤ m n) (hl : ∀ n, 0 ≤ L n) (hu : ∀ n, L n ≤ 3 * m n)
    (hM : ∀ n, 4 * M n = 2 + m n + L n)
    (shellTest : Tendsto L atTop (𝓝 0) → Tendsto m atTop (𝓝 0)) :
    (Tendsto M atTop (𝓝 (1 / 2)) ↔ Tendsto m atTop (𝓝 0)) ∧
    (Tendsto (fun n => exp (L n)) atTop (𝓝 1) ↔ Tendsto m atTop (𝓝 0)) := by
  have he (h : Tendsto m atTop (𝓝 0)) : Tendsto L atTop (𝓝 0) :=
    squeeze_zero hl hu (by simpa using h.const_mul 3)
  constructor
  · constructor
    · intro h
      apply squeeze_zero hm (g := fun n => 4 * M n - 2)
      · intro n
        linarith [hl n,hM n]
      · convert (h.const_mul 4).sub_const 2 using 2
        norm_num
    · intro h
      have e : M = fun n => (2 + m n + L n) / 4 := by
        funext n
        linarith [hM n]
      rw [e]
      convert (((h.const_add 2).add (he h)).div_const 4) using 2
      norm_num
  · constructor
    · intro h
      apply shellTest
      simpa using h.log (by norm_num : (1 : ℝ) ≠ 0)
    · intro h
      simpa using (he h).rexp

/-- A uniform family of fixed-threshold estimates yields a criterion with
no choice of growth rate for the threshold. The witness can depend on n. -/
theorem thresholds {m L : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (cost : ℕ → ℝ → ℝ)
    (hm : ∀ n, 0 ≤ m n) (hl : ∀ n, 0 ≤ L n) (hu : ∀ n, L n ≤ 3 * m n)
    (trial : ∀ n b, 1 ≤ b → m n ≤ C * (1 / b + cost n b))
    (lower : ∀ b, 1 ≤ b → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ n, L n < δ → cost n b < ε)
    (hn : ∀ n b, 0 ≤ cost n b) :
    (Tendsto L atTop (𝓝 0) ↔ ∀ b, 1 ≤ b → Tendsto (fun n => cost n b) atTop (𝓝 0)) ∧
      (Tendsto L atTop (𝓝 0) ↔ Tendsto m atTop (𝓝 0)) := by
  have forward (h : Tendsto L atTop (𝓝 0)) (b : ℝ) (hb : 1 ≤ b) :
      Tendsto (fun n => cost n b) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨δ,hd,hp⟩ := lower b hb ε he
    filter_upwards [h.eventually (gt_mem_nhds hd)] with n h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n b)]
    exact hp n h1
  have back (h : ∀ b, 1 ≤ b → Tendsto (fun n => cost n b) atTop (𝓝 0)) :
      Tendsto m atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    let b := 1 + 2 * C / ε
    have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
    have hb' : 0 < b := by linarith
    have h1 : 1 / b < ε / (2 * C) := by
      rw [div_lt_div_iff₀ hb' (by positivity)]
      unfold b
      field_simp
      linarith
    filter_upwards [(h b hb).eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * C)))]
      with n h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm n)]
    apply (trial n b hb).trans_lt
    calc
      _ < C * (ε / (2 * C) + ε / (2 * C)) := by gcongr
      _ = ε := by field_simp; ring
  have rev (h : Tendsto m atTop (𝓝 0)) : Tendsto L atTop (𝓝 0) :=
    squeeze_zero hl hu (by simpa using h.const_mul 3)
  exact ⟨⟨forward,fun h => rev (back h)⟩,⟨fun h => back (forward h), rev⟩⟩

end RotationRodScreen
