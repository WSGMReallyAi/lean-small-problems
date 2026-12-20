module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # A growth certificate on the actual state space, and a gyroscopic obstruction -/
@[expose] public section
noncomputable section
namespace RotationDomainTime

variable {X : Type*}

/-- X can be the constraint quotient, with time included for a nonautonomous flow. -/
theorem certificate (T : X → X) (E : X → ℝ) {r C : ℝ} (hr : 0 < r) :
    (∀ x n, E (T^[n] x) ≤ r ^ n * (C * E x)) ↔
    ∃ L : X → ℝ, (∀ x, E x ≤ L x) ∧ (∀ x, L x ≤ C * E x) ∧
      ∀ x, L (T x) ≤ r * L x := by
  constructor
  · intro h
    let S (x : X) : Set ℝ := Set.range (fun n : ℕ => E (T^[n] x) / r ^ n)
    have hne (x : X) : (S x).Nonempty := Set.range_nonempty _
    have hu (x : X) (z : ℝ) (hz : z ∈ S x) : z ≤ C * E x := by
      obtain ⟨n,rfl⟩ := hz
      exact (div_le_iff₀ (pow_pos hr n)).mpr (by rw [mul_comm]; exact h x n)
    have hb (x : X) : BddAbove (S x) := ⟨C * E x, fun z hz => hu x z hz⟩
    refine ⟨fun x => sSup (S x), fun x => ?_, fun x => csSup_le (hne x) (hu x), fun x => ?_⟩
    · apply le_csSup (hb x)
      exact ⟨0, by simp⟩
    · apply csSup_le (hne _)
      rintro z ⟨n,rfl⟩
      have hn : E (T^[n + 1] x) / r ^ (n + 1) ≤ sSup (S x) :=
        le_csSup (hb x) ⟨n + 1,rfl⟩
      rw [Function.iterate_succ_apply, pow_succ, ← div_div] at hn
      rw [mul_comm]
      exact (div_le_iff₀ hr).mp hn
  · rintro ⟨L,hl,hu,ht⟩ x n
    have h (y : X) (k : ℕ) : L (T^[k] y) ≤ r ^ k * L y := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (ht _).trans (mul_le_mul_of_nonneg_left ih hr.le)
    exact (hl _).trans ((h x n).trans
      (mul_le_mul_of_nonneg_left (hu x) (pow_pos hr n).le))

theorem combine {ι : Type*} (s : Finset ι) (e f : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, f i ≤ C * e i) :
    (∑ i ∈ s, f i) ≤ C * ∑ i ∈ s, e i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- The rotating - frame oscillator has the same negative configuration
energy for all b, but a second positive integral if b² > k. -/
def extra (b k x y v w : ℝ) :=
  (v - b * y) ^ 2 + (w + b * x) ^ 2 + (b ^ 2 - k) * (x ^ 2 + y ^ 2)

theorem gyroscopic (b k x y v w : ℝ) :
    let a := k * x + 2 * b * w
    let c := k * y - 2 * b * v
    2 * v * a + 2 * w * c - 2 * k * (x * v + y * w) = 0 ∧
    2 * (v - b * y) * (a - b * w) + 2 * (w + b * x) * (c + b * v) +
      2 * (b ^ 2 - k) * (x * v + y * w) = 0 := by
  dsimp
  constructor <;> ring

theorem bounded {b k x y v w : ℝ} (h : k < b ^ 2) :
    x ^ 2 + y ^ 2 ≤ extra b k x y v w / (b ^ 2 - k) := by
  rw [le_div_iff₀ (sub_pos.mpr h)]
  unfold extra
  nlinarith [sq_nonneg (v - b * y), sq_nonneg (w + b * x)]

theorem mode {α b k : ℝ} (h : α ^ 2 = k - b ^ 2) :
    α ^ 2 - (-b) ^ 2 - 2 * b * (-b) - k = 0 ∧ 2 * α * (-b) + 2 * b * α = 0 := by
  constructor <;> linarith

theorem negative {k : ℝ} (h : 0 < k) :
    (0 : ℝ) ^ 2 + 0 ^ 2 - k * (1 ^ 2 + 0 ^ 2) < 0 := by linarith

theorem lapse (N b x p : ℝ) :
    N * (x ^ 2 + p ^ 2) + 2 * b * x * p = N * (p + x) ^ 2 + 2 * (b - N) * x * p := by ring

theorem ergo {N b : ℝ} (h : N < b) :
    N * ((1:ℝ) ^ 2 + (-1) ^ 2) + 2 * b * 1 * (-1) < 0 := by linarith

end RotationDomainTime
