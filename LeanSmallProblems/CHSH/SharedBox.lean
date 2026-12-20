module

public import LeanSmallProblems.CHSH.SharedNoise

/-! # Robust TV feasibility on affine families

The response law may follow a parameter vector, but one common list must
work throughout the box. For physical target laws one must also verify
the unit-ball condition on the family of target vectors.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Ranges
open Parity Noise
variable {I J Y E : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def family (T : Table J Y E) (B : I → Table J Y E) (x : I → ℝ) :=
  T + ∑ i, x i • B i

def Robust (D : Set J) (T : Table J Y E) (B : I → Table J Y E) (r : I → ℝ) (δ : ℝ) :=
  ∀ x : I → ℝ, (∀ i, |x i| ≤ r i) → Works D (family T B x) 1 δ

lemma max_box {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (b : I → ℝ) :
    IsGreatest {v : ℝ | ∃ x : I → ℝ, (∀ i, |x i| ≤ r i) ∧ v = ∑ i, x i * b i}
      (∑ i, r i * |b i|) := by
  constructor
  · refine ⟨fun i => if 0 ≤ b i then r i else -r i,?_,?_⟩
    · intro i
      dsimp only
      split <;> simp [abs_of_nonneg (hr i)]
    · apply sum_congr rfl
      intro i _
      dsimp only
      split
      · rename_i h; rw [abs_of_nonneg h]
      · rename_i h; rw [abs_of_neg (lt_of_not_ge h)]; ring
  · rintro _ ⟨x,hx,rfl⟩
    refine sum_le_sum fun i _ => ?_
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hx i)

variable [Nonempty Y] [FiniteDimensional ℝ E] {T : Table J Y E} {r : I → ℝ}
  {D : Set J} {B : I → Table J Y E} {δ : ℝ}

theorem robust_iff (hr : ∀ i, 0 ≤ r i) (hd : 0 ≤ δ) :
    Robust D T B r δ ↔
      ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c →
        f T + ∑ i, r i * |f (B i)| ≤ c + 2*δ * ‖f‖ := by
  constructor
  · intro h f c hc
    obtain ⟨x,hx,he⟩ := (max_box hr (fun i => f (B i))).1
    have p := (noisy_iff 1 hd).mp (h x hx) f c hc
    simp only [one_mul, family, map_add, map_sum, map_smul, smul_eq_mul] at p
    rw [he]
    exact p
  · intro h x hx
    apply (noisy_iff 1 hd).mpr
    intro f c hc
    simp only [one_mul, family, map_add, map_sum, map_smul, smul_eq_mul]
    exact (add_le_add_right ((max_box hr (fun i => f (B i))).2 ⟨x,hx,rfl⟩) _).trans (h f c hc)

theorem robust_budget_iff (hr : ∀ i, 0 ≤ r i) (hd : 0 ≤ δ) (n : ℕ) :
    (∃ D : Set J, D.Nonempty ∧ D.ncard ≤ n ∧ Robust D T B r δ) ↔
      ∃ D : Set J, D.Nonempty ∧ D.ncard ≤ n ∧
        ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c →
          f T + ∑ i, r i * |f (B i)| ≤ c + 2*δ * ‖f‖ := by
  simp_rw [robust_iff hr hd]

/-- A signed parameter on a line. Every price test gives an upper
bound, a lower bound, or a condition on the fixed part. -/
theorem line_iff {V : Table J Y E} (t : ℝ) (hd : 0 ≤ δ) :
    Works D (T + t • V) 1 δ ↔
    ∀ (f : Table J Y E →L[ℝ] ℝ) (c : ℝ), Prices D f c →
      (0 < f V → t ≤ (c + 2*δ * ‖f‖ - f T) / f V) ∧
      (f V < 0 → (c + 2*δ * ‖f‖ - f T) / f V ≤ t) ∧
      (f V = 0 → f T ≤ c + 2*δ * ‖f‖) := by
  rw [noisy_iff 1 hd]
  simp only [one_mul, map_add, map_smul, smul_eq_mul]
  constructor
  · intro h f c hc
    have p := h f c hc
    refine ⟨fun hp => (le_div_iff₀ hp).mpr (by linarith),
      fun hn => (div_le_iff_of_neg hn).mpr (by linarith),?_⟩
    intro e
    simpa [e] using p
  · intro h f c hc
    obtain ⟨p,n,z⟩ := h f c hc
    rcases lt_trichotomy (f V) 0 with hl|he|hr
    · linarith [(div_le_iff_of_neg hl).mp (n hl)]
    · simpa [he] using z he
    · linarith [(le_div_iff₀ hr).mp (p hr)]

end CHSH.Quantum.Shared.Ranges
