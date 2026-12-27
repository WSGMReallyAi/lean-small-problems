module
public import LeanSmallProblems.BlackHoles.RotationFloorTreeScale
public import LeanSmallProblems.BlackHoles.RotationFloorTreeShield

/-! # A single initial barrier for a sequence of branching intervals

The spine consists of intervals D. A right turn leads to the next D and
can skip a whole side tree. All velocities here are in units of the local
height times the square root of its relative squared drop.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSpine
open RotationFloorTreeScale

/-- The actual shortening when the square root of the drop grows by a factor r. -/
theorem shortening {β r : ℝ} (hb : 0 ≤ β) (ub : β ≤ 1) (hr : 1 ≤ r) :
    β ≤ 1 - (1 - β) / r ∧ 1 - (1 - β) / r ≤ β + (r - 1) := by
  have pos : 0 < r := by linarith
  have lo : (1 - β) / r ≤ 1 - β := by
    rw [div_le_iff₀ pos]
    linarith only [mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr hr)]
  have hi : 1 - β - (r - 1) ≤ (1 - β) / r := by
    rw [le_div_iff₀ pos]
    linarith only [sq_nonneg (r - 1), mul_nonneg hb (sub_nonneg.mpr hr)]
  constructor <;> linarith

/-- Only the first interval must cover a full unit in the new scale.
Its excess width still leaves a positive entry angle. -/
theorem firstWidth {r δ : ℝ} (hr : 1 ≤ r) (ur : r ≤ 1 + a ^ 3 / 64)
    (ld : a ^ 3 ≤ δ) :
    1 ≤ (1 + a ^ 3 / 64) / r ∧ (1 + a ^ 3 / 64) / r ≤ 1 + δ / 64 := by
  have pos : 0 < r := by linarith
  constructor
  · rw [le_div_iff₀ pos, one_mul]
    exact ur
  · rw [div_le_iff₀ pos]
    have pd : 0 ≤ δ := le_trans (by norm_num [a]) ld
    linarith only [hr, ld, mul_nonneg pd (sub_nonneg.mpr hr)]

/-- A bounded next velocity suffices even when the total remaining drop
is much larger than the drop of this single interval. -/
theorem bridge {Y Z : ℝ} (py : 0 ≤ Y) (uy : Y ≤ 2 * a ^ 2)
    (skip : Z ≤ 3 * a ^ 6 + 2 * Y ^ 2) : Z ≤ 9 * a ^ 4 := by
  have sq := pow_le_pow_left₀ py uy 2
  norm_num [a] at *
  linarith

theorem localHeight {W δ Z : ℝ} (pd : 0 ≤ δ) (ud : δ ≤ 1 / 4) (pw : 0 ≤ W)
    (uz : Z ≤ 9 * a ^ 4) (shell : 1 - (1 + Z) * δ ≤ W ^ 2) :
    1 - 2 * δ ≤ W := by
  have l : Z ≤ 1 := uz.trans (by norm_num [a])
  nlinarith only [shell, pd, pw, ud, mul_le_mul_of_nonneg_right l pd,
    mul_le_mul_of_nonneg_right ud pd]

theorem spineEntry {X β δ Z : ℝ} (ub : β ≤ 1.01 * a ^ 2)
    (ud : δ ≤ 2 * a ^ 3) (uz : Z ≤ 9 * a ^ 4)
    (step : X ≤ β + 2 * δ + Z / 2) : X ≤ 2 * a ^ 2 := by
  norm_num [a] at *
  linarith

/-- At the first, slightly longer, interval the incoming velocity is O(δ). -/
theorem firstEntry {X Q δ Z : ℝ} (ld : a ^ 3 ≤ δ) (uz : Z ≤ 9 * a ^ 4)
    (platform : X + (1 - 2 * δ) ≤ Q) (shell : Q ^ 2 ≤ 1 + Z) :
    X ≤ 2.1 * δ := by
  have h := sq_nonneg (Q - 1)
  norm_num [a] at *
  linarith

/-- The slightly longer first interval is allowed a transport error of 9δ. -/
theorem firstMemory {X G δ H S K : ℝ} (ld : a ^ 3 ≤ δ) (speed : X ≤ 2.1 * δ)
    (late : G ≤ 3 * a ^ 4) (ratio : S ≤ 4 * max X G)
    (ph : 0 ≤ H) (uh : H ≤ 1) (carry : K ≤ 2 * H * S + 9 * δ) :
    K ≤ 32 * δ := by
  have pd : 0 ≤ δ := le_trans (by norm_num [a]) ld
  have ug : G ≤ 2.1 * δ := by norm_num [a] at ld late; linarith
  have us := ratio.trans (mul_le_mul_of_nonneg_left (max_le speed ug) (by norm_num))
  linarith only [carry, pd, mul_le_mul_of_nonneg_left us ph,
    mul_le_mul_of_nonneg_right uh pd]

/-- On every later D the drop ratio can stay of order one. -/
theorem spineMemory {X G ρ d H S K : ℝ} (pd : 0 < d) (pr : 1 / 5 ≤ ρ)
    (speed : X ≤ 2 * a ^ 2) (late : G ≤ 3 * a ^ 4) (ratio : S ≤ 4 * max X G)
    (ph : 0 ≤ H) (uh : H ≤ 32 * d) (carry : K ≤ 2 * H * S + 8 * (d * ρ)) :
    K ≤ 32 * (d * ρ) := by
  apply RotationFloorTreeShield.next pd (by linarith) ph uh _ carry
  have us := ratio.trans (mul_le_mul_of_nonneg_left (max_le_max speed late) (by norm_num))
  norm_num [a, max_def] at us
  linarith

/-- Exit obstruction for general shortening, including the D intervals. -/
theorem terminal {ρ β S P u : ℝ} (pr : 0 < ρ) (ur : ρ ≤ 2)
    (ub : β ≤ ρ / 10000) (ps : 0 < S) (pu : 0 ≤ u)
    (late : 1 + ρ / 1024 ≤ u ^ 2)
    (integral : S * (1 - β) * ((1 + u) / 2) ≤ P) : S < P := by
  have boost : 1 + ρ / 3072 ≤ u := by nlinarith
  have strict : 1 < (1 - ρ / 10000) * (1 + ρ / 6144) := by
    nlinarith only [pr, mul_le_mul_of_nonneg_right ur pr.le]
  have factor : 1 < (1 - β) * ((1 + u) / 2) :=
    strict.trans_le (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  rw [mul_assoc] at integral
  exact (lt_mul_of_one_lt_right ps factor).trans_le integral

/-- Successive unbranched gates square away the incoming error. The gate
nearest the side tree need not itself have velocity O(δ). -/
theorem gates {X : ℕ → ℝ} {E b : ℝ} {n : ℕ} (pe : 0 ≤ E) (ue : E ≤ 1 / 8)
    (px : ∀ i, 0 ≤ X i) (init : X 0 ≤ b / 2)
    (step : ∀ i < n, X (i + 1) ≤ E + X i ^ 2) :
    X n ≤ 2 * E + b ^ (2 ^ n) / 2 := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have prev := ih fun i hi => step i (by omega)
    have sq := pow_le_pow_left₀ (px n) prev 2
    rw [pow_succ 2 n, pow_mul]
    nlinarith only [step n (by omega), sq, sq_nonneg (2 * E - b ^ (2 ^ n) / 2),
      mul_le_mul_of_nonneg_right ue pe]

end RotationFloorSpine
