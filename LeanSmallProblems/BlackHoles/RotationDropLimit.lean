module
public import LeanSmallProblems.BlackHoles.RotationDropPhase
public import LeanSmallProblems.BlackHoles.RotationDropMetric

/-! # Boundary comparison, integral identities and coexistence -/
@[expose] public section
noncomputable section
namespace RotationDropLimit
open Filter Topology RotationDropPhase

theorem balance {e m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m)
    (h : ∀ t : ℝ, 0 < t → e + m ≤ t * e + m / t) : e = m := by
  by_cases H : e + m = 0
  · linarith
  by_cases E : e = 0
  · have h₂ := h 2 (by norm_num)
    linarith
  have hp : 0 < e := lt_of_le_of_ne he (Ne.symm E)
  have hs : 0 < e + m := lt_of_le_of_ne (add_nonneg he hm) (Ne.symm H)
  have hx := h ((e + m) / (2 * e)) (by positivity)
  field_simp at hx
  nlinarith [sq_nonneg (e - m)]

theorem twist_change (Y ψ χ ψ' χ' rest : ℝ) :
    (Y - 2 * (ψ' * χ + ψ * χ')) - rest =
    Y - rest - 4 * ψ * χ' + 2 * (ψ * χ' - χ * ψ') := by ring

theorem boundary {old new gap h a b lo hi side : ℝ}
    (e : new + gap ≤ old -
      ((2 * (b - h) * hi - 2 * (a - h) * lo) - 2 * side) / 2)
    (hb : h ≤ b) (hp : 0 ≤ hi) :
    new + gap ≤ old + (a - h) * lo + side := by
  linarith only [e, mul_nonneg (sub_nonneg.mpr hb) hp]

theorem loop_bound {m B D C j s : ℝ} (hj : 0 < j) (hs : 0 < s)
    (hb : B ≤ m + C * j / (s * Real.sqrt j))
    (hd : D ≤ C * (s * Real.sqrt j)) :
    B + (1 / s ^ 2) * D ≤ m + 2 * C * Real.sqrt j / s := by
  have he : j / (s * Real.sqrt j) = Real.sqrt j / s := by
    field_simp
    rw [Real.sq_sqrt hj.le]
  rw [mul_div_assoc, he] at hb
  have H := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / s ^ 2)
  have e : 1 / s ^ 2 * (C * (s * Real.sqrt j)) = C * Real.sqrt j / s := by field_simp
  rw [e] at H
  rw [← mul_div_assoc] at hb
  rw [mul_assoc (2 : ℝ), mul_div_assoc (2 : ℝ)]
  linarith

variable {X : Type*} {B D : X → ℝ} {m p : ℝ}

/-- Analytic inputs are convergence of the energy components along the selected
minimizers and exclusion of an inactive limit for positive scalar energy. -/
theorem coexist {x : ℕ → X} {q : ℕ → ℝ} {y : X}
    (h : wins B D m p) (hd : ∀ z, 0 ≤ D z)
    (hz : ∀ z, D z = 0 → m ≤ B z)
    (hq : Tendsto q atTop (𝓝 p)) (hb : Tendsto (fun n => B (x n)) atTop (𝓝 (B y)))
    (hs : Tendsto (fun n => D (x n)) atTop (𝓝 (D y)))
    (hx : ∀ n, B (x n) + q n * D (x n) < m)
    (gap : D y = 0 → ∀ᶠ n in atTop, D (x n) = 0) :
    B y + p * D y = m ∧ 0 < D y := by
  have he := le_of_tendsto (hb.add (hq.mul hs)) (Eventually.of_forall fun i => (hx i).le)
  refine ⟨le_antisymm he (h y),lt_of_le_of_ne (hd y) ?_⟩
  intro e
  obtain ⟨i,hi⟩ := (gap e.symm).exists
  exact (active (hd (x i)) (hz (x i)) (hx i)).ne' hi

theorem scale {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    b ≤ 1 / s ^ 2 ↔ s ≤ 1 / Real.sqrt b := by
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have h := Real.sq_sqrt hb.le
  have ht : 0 ≤ s * Real.sqrt b := by positivity
  have he : (s * Real.sqrt b) ^ 2 = b * s ^ 2 := by rw [mul_pow, h, mul_comm]
  constructor <;> intro H <;> nlinarith

end RotationDropLimit
