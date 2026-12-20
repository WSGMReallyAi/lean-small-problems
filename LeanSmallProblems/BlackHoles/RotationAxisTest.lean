module
public import LeanSmallProblems.BlackHoles.RotationAxisPotential
public import LeanSmallProblems.BlackHoles.RotationAxisDecay

/-! # A source test at successive scales, including the two rod endpoints -/
@[expose] public section
noncomputable section
namespace RotationAxisTest
open Filter Topology

/-- d = E(r)/r, m is the accumulated source correction in a geometric shell.
The first and third hypotheses about the energy come from the PDE comparison. -/
structure Scales (d m n : ℕ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  energy : ∀ i, 0 ≤ d i
  source : ∀ i, 0 ≤ m i
  radial : ∀ i, 0 ≤ n i
  law : ∀ i, d (i + 1) + n i = d i + m i
  control : ∀ i, m i ≤ 252 * d i
  step : ∀ i, d i ≤ ε → d (i + 1) ≤ d i / 8
  fill : ∀ L : ℝ, Tendsto d atTop (𝓝 L) → Tendsto n atTop (𝓝 0) →
    Tendsto m atTop (𝓝 0) → ∀ η > (0 : ℝ), ∃ᶠ j in atTop, d j ≤ η

variable {d m n : ℕ → ℝ} {ε : ℝ}

theorem geometric (s : Scales d m n ε) {i : ℕ} (hi : d i ≤ ε) (j : ℕ) :
    d (i + j) ≤ ε * (1 / 8) ^ j := by
  exact RotationAxisDecay.iterate (d := fun k => d (i + k)) s.pos hi
    (fun k hk => s.step (i + k) hk) j

theorem test (s : Scales d m n ε) : Summable m ↔ ∃ i, d i ≤ ε := by
  constructor
  · intro hs
    have ht := RotationAxisPotential.remove s.energy s.source s.radial s.law hs s.fill
    obtain ⟨i,h⟩ := (ht.eventually (gt_mem_nhds s.pos)).exists
    exact ⟨i,h.le⟩
  · rintro ⟨i,hi⟩
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)
    rw [← summable_nat_add_iff i]
    apply Summable.of_nonneg_of_le (fun j => s.source _) _ ((hg.mul_left ε).mul_left 252)
    intro j
    rw [Nat.add_comm j i]
    exact (s.control _).trans (mul_le_mul_of_nonneg_left (geometric s hi j) (by norm_num))

theorem zero_iff (s : Scales d m n ε) : Summable m ↔ Tendsto d atTop (𝓝 0) := by
  refine ⟨fun hs => RotationAxisPotential.remove s.energy s.source s.radial s.law hs s.fill, ?_⟩
  intro h
  obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds s.pos)).exists
  exact (test s).mpr ⟨i,hi.le⟩

theorem singular (s : Scales d m n ε) (h : ¬ Summable m) (i : ℕ) : ε < d i :=
  lt_of_not_ge fun hi => h ((test s).mpr ⟨i,hi⟩)

theorem threshold {κ C m h ε : ℝ} (hk : 0 < κ) (hh : 0 < h)
    (hm : 2 * m ≤ ε * κ * h) (hc : 2 * C * κ ^ 2 ≤ ε) :
    m / (κ * h) + C * κ ^ 2 ≤ ε := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hc (mul_pos hk hh).le]

/-- One length works for an entire box of prescribed charges and spins. -/
theorem box {ι : Type*} [Fintype ι] (Q q : ι → ℝ) {J j h c : ℝ}
    (hq : ∀ i, |Q i| ≤ q i) (hj : |J| ≤ j) (hh : 0 < h)
    (hc : 2 * (∑ i, q i ^ 2) / h ^ 2 + 4 * j ^ 2 / h ^ 4 < c) :
    2 * (∑ i, Q i ^ 2) / h ^ 2 + 4 * J ^ 2 / h ^ 4 < c := by
  have h1 : ∑ i, Q i ^ 2 ≤ ∑ i, q i ^ 2 := by
    exact Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq i) 2
  have h2 : J ^ 2 ≤ j ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
  apply lt_of_le_of_lt _ hc
  exact add_le_add
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem choose_scale {q j h c : ℝ} (hh : 0 < h)
    (hq : 4 * q ^ 2 < c * h ^ 2) (hj : 8 * j ^ 2 < c * h ^ 4) :
    2 * q ^ 2 / h ^ 2 + 4 * j ^ 2 / h ^ 4 < c := by
  have h1 : 2 * q ^ 2 / h ^ 2 < c / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h2 : 4 * j ^ 2 / h ^ 4 < c / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

end RotationAxisTest
