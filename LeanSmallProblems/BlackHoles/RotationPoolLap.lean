module
public import LeanSmallProblems.BlackHoles.RotationPoolGram

/-! # A common twist reserve and both sides of the comparison -/
@[expose] public section
noncomputable section
namespace RotationPoolLap
open RotationJointVector RotationVectorBridge RotationPoolRow RotationPoolGram

/-- Keeping the U²Z² term produces a constant coefficient for Z². -/
theorem reserve (j : Jet) (pp qq z b : ℝ) :
    let r := 1 + b / 4
    4 * remQ 4 r pp qq z j =
      4 * (P 4 pp j + Q 4 r qq j - (4 - b) * j.xx * qq) +
      (4 - b) * W 4 r j * (qq + z ^ 2) + b * shiftQ 2 qq z j + 2 * b * z ^ 2 := by
  simp only [remQ, shiftQ, W]
  ring

variable {ι : Type*} [Fintype ι] {G : ι → ι → ℝ} {b : ℝ} {τ σ : ι → ℝ}

def den (b : ℝ) (x : ι → ℝ) (u : ℝ) := 1 + 4 * (sqn x + (1 + b / 4) * u ^ 2)

theorem denBounds (hb : 0 < b) (x : ι → ℝ) (u : ℝ) :
    4 * sqn x < den b x u ∧ 0 < den b x u ∧ ∀ i, 1 + 4 * x i ^ 2 ≤ den b x u := by
  have e : 1 + 4 * sqn x ≤ den b x u := by
    unfold den
    linarith only [show 0 ≤ (1 + b / 4) * u ^ 2 by positivity]
  refine ⟨by linarith, by linarith [sqn_nonneg x], fun i => ?_⟩
  have t : x i ^ 2 ≤ sqn x :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

theorem lowerLap (G : ι → ι → ℝ) (x p q X : ι → ℝ) (u T z r : ℝ) (hr : 0 ≤ r) :
    let j := jet G x p q X u T
    4 * (sqn p - sqn q) + 4 * remQ 4 r (sqn p) (sqn q) z j / W 4 r j ≤
      lap 4 r (sqn p) (sqn q) z j := by
  intro j
  let m := fun i => p i - 2 * X i - 2 * r * u * q i
  have e : MM r (sqn p) (sqn q) j = sqn m := by
    simp only [MM, j, jet, sqn, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold m
    ring
  have f : xM r j = ∑ i, x i * m i := by
    simp only [xM, j, jet, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold m
    ring
  apply lower (by norm_num) hr (sqn_nonneg x)
  · rw [e]
    exact sqn_nonneg m
  · rw [e, f]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x m

variable [DecidableEq ι]

def side (G : ι → ι → ℝ) (b : ℝ) (τ x p q X : ι → ℝ) (u T z : ℝ) :=
  lap 4 (1 + b / 4) (sqn p) (sqn q) z (jet G x p q X u T) +
  ∑ i, ∑ k, cross G τ x p q i k

/-- The remaining longitudinal costs will be absorbed by the opposite field. -/
theorem common (h : Test G b τ σ) (x p q X : ι → ℝ) (u T z : ℝ) :
    4 * (sqn p - sqn q) + (4 - b) * (sqn q + z ^ 2) ≤
      side G b τ x p q X u T z +
      (∑ i, 8 * (3 - G i i) * x i ^ 2 * p i ^ 2) / den b x u := by
  let j := jet G x p q X u T
  let r := 1 + b / 4
  obtain ⟨_, hw, he⟩ := denBounds h.pos x u
  have l := lowerLap G x p q X u T z r (by unfold r; linarith [h.pos])
  have e := gram h x p q X u T he
  have t := reserve j (sqn p) (sqn q) z b
  have k : 0 ≤ shiftQ 2 (sqn q) z j := shift_nonneg (sqn_nonneg q) (sqn_nonneg x)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x q) _ _
  change 4 * _ + 4 * remQ 4 r _ _ z j / den b x u ≤ _ at l
  let c := ∑ i, ∑ k, cross G τ x p q i k
  let d := ∑ i, 8 * (3 - G i i) * x i ^ 2 * p i ^ 2
  have m : (4 - b) * (sqn q + z ^ 2) ≤
      4 * remQ 4 r (sqn p) (sqn q) z j / den b x u + c + d / den b x u := by
    change 4 * remQ 4 r _ _ _ j = 4 * (P 4 _ j + Q 4 r _ j - (4 - b) * sqn x * _) +
      (4 - b) * den b x u * _ + _ + _ at t
    field_simp
    unfold c d r j at *
    linarith only [e, t, mul_nonneg h.pos.le k, mul_nonneg h.pos.le (sq_nonneg z)]
  unfold side
  unfold r j at l m
  unfold c d at m
  linarith only [l, m]

def gain (G : ι → ι → ℝ) (b : ℝ) (y p : ι → ℝ) :=
  ∑ i, (4 - b) * (1 - frac (G i i) (y i)) * p i ^ 2

def mass (G : ι → ι → ℝ) (τ y p : ι → ℝ) (z : ℝ) :=
  ∑ i, row (G i i) (τ i) (y i) (p i) z

omit [DecidableEq ι] in
theorem absorb (h : Test G b τ σ) (x y p : ι → ℝ) (u z : ℝ) :
    (∑ i, 8 * (3 - G i i) * x i ^ 2 * p i ^ 2) / den b x u + gain G b y p ≤
      mass G τ y p z + (4 - b) * sqn p + z ^ 2 := by
  obtain ⟨hl, hw, he⟩ := denBounds h.pos x u
  let t := fun i => 4 * x i ^ 2 / den b x u
  have hs : (∑ i, t i) ≤ 1 := by
    unfold t
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hw]
    exact hl.le
  have m : (∑ i, t i * z ^ 2) ≤ z ^ 2 := by
    rw [← Finset.sum_mul]
    simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg z)
  refine le_trans ?_ (add_le_add_right m _)
  simp only [gain, mass, sqn, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have k := rowBound (h.diag i) ((h.nonneg i).trans (h.weight i)) (h.strong i)
    h.top (h.weak i) (show 0 ≤ t i by unfold t; positivity)
    (by unfold t; rw [div_le_one hw]; linarith [he i]) (y i) (p i) z
  unfold t at *
  unfold sqn at *
  convert k using 1
  ring

/-- The two central logarithms, all weighted cross terms and the two row sums.
Independent nonnegative squares in the chain rule have already been omitted. -/
theorem comparison (h : Test G b τ σ) (x y p q X Y : ι → ℝ) (u v T S z : ℝ) :
    gain G b x q + gain G b y p + 2 * (3 - b) * z ^ 2 ≤
      side G b τ x p q X u T z + side G b τ y q p Y v S (-z) +
      mass G τ x q z + mass G τ y p (-z) := by
  linarith only [common h x p q X u T z, common h y q p Y v S (-z),
    absorb h x y p u (-z), absorb h y x q v z]

end RotationPoolLap
