module
public import LeanSmallProblems.BlackHoles.RotationFloorRolle
public import LeanSmallProblems.BlackHoles.RotationFloorSeparation

/-! # Summable deviations from the limiting mass
A derivative bound of order n+2 with growth exponent a suffices for
p n > 2 + a. The index n may be chosen separately for each p.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTail
open Set Real Finset

theorem oneBlock {n : ℕ} {t A C L x s a b p K : ℝ}
    (pn : 0 < n) (pt : 0 < t) (pa : 0 < A) (pc : 0 < C) (pl : 0 ≤ L)
    (ps : 0 ≤ s) (pk : 0 < K) (scale : K ^ n = A * C ^ s)
    (eq : p * n = 2 + s) (rate : n * b = s - a)
    (height : t ^ 2 ≤ A * exp (a * x) * L ^ n) (dist : t ≤ C * exp (-x)) :
    t ^ p ≤ K * L * exp (-b * x) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) pn.ne').mp
  have d := rpow_le_rpow pt.le dist ps
  rw [mul_rpow pc.le (exp_pos _).le, ← exp_mul] at d
  rw [← rpow_mul_natCast pt.le, eq, rpow_add pt, rpow_two, mul_pow, mul_pow, scale,
    ← exp_natCast_mul]
  have u := mul_le_mul height d (rpow_nonneg pt.le s) (by positivity)
  apply u.trans_eq
  calc
    _ = A * C ^ s * L ^ n * (exp (a * x) * exp (-x * s)) := by ring
    _ = _ := by
      rw [← exp_add, show a * x + -x * s = (n : ℝ) * (-b * x) by
        nlinarith only [congrArg (fun y => y * x) rate]]

theorem weight {x y b : ℝ} (pb : 0 < b) :
    (x - y) * exp (-b * x) ≤ (exp (-b * y) - exp (-b * x)) / b := by
  rw [le_div_iff₀ pb]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b * (x - y))) (exp_pos (-b * x)).le
  rw [← exp_add, show b * (x - y) + -b * x = -b * y by ring] at h
  linarith

theorem telescope {g h : ℕ → ℝ} {n : ℕ} (pg : ∀ i, 0 ≤ g i)
    (ph : ∀ i, 0 ≤ h i) (diff : ∀ i, g (i + n) ≤ h i - h (i + n)) :
    Summable g := by
  apply (summable_nat_add_iff n).mp
  apply summable_of_sum_range_le (c := ∑ i ∈ range n, h i) (fun i => pg _)
  intro N
  apply (sum_le_sum (s := range N) (fun i _ => diff i)).trans
  rw [sum_sub_distrib]
  have h1 := sum_range_add h N n
  have h2 := sum_range_add h n N
  rw [Nat.add_comm N n] at h1
  simp only [Nat.add_comm n] at h2
  have more : 0 ≤ ∑ i ∈ range n, h (N + i) := sum_nonneg (fun i _ => ph _)
  rw [Nat.add_comm N n] at h2
  linarith

theorem summable {n : ℕ} {A C p a : ℝ} {e t : ℕ → ℝ}
    (pn : 0 < n) (pa : 0 < A) (pc : 0 < C) (na : 0 ≤ a)
    (rate : 2 + a < p * n) (inc : StrictMono e) (pt : ∀ i, 0 < t i)
    (dist : ∀ i, t i ≤ C * exp (-e i))
    (block : ∀ i, t (i + n) ^ 2 ≤ A * exp (a * e (i + n)) * (e (i + n) - e i) ^ n) :
    Summable (fun i => t i ^ p) := by
  let s := p * n - 2
  let b := (s - a) / n
  let K := (A * C ^ s) ^ (n : ℝ)⁻¹
  have pos : 0 < (n : ℝ) := by positivity
  have h : a < s := by unfold s; linarith
  have pb : 0 < b := div_pos (sub_pos.mpr h) pos
  have pk : 0 < K := by unfold K; positivity
  have scale : K ^ n = A * C ^ s := by
    rw [← rpow_natCast]
    exact rpow_inv_rpow (by positivity) pos.ne'
  refine telescope (n := n) (h := fun i => K / b * exp (-b * e i))
    (fun i => rpow_nonneg (pt i).le p) (fun i => by positivity) ?_
  intro i
  have m := oneBlock pn (pt (i + n)) pa pc
    (sub_nonneg.mpr (inc.monotone (Nat.le_add_right i n))) (na.trans h.le) pk scale
    (by unfold s; ring : p * n = 2 + s) (by unfold b; field_simp : (n : ℝ) * b = s - a)
    (block i) (dist (i + n))
  rw [mul_assoc] at m
  refine m.trans ((mul_le_mul_of_nonneg_left (weight pb) pk.le).trans_eq ?_)
  ring

/-- Use critical points, one curvature witness per block, and the
two bounds on the remaining mass from the separation theorem. -/
theorem fromEndpoints {n : ℕ} {A C p a : ℝ} {e t h : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (pn : 0 < n) (pa : 0 < A) (pc : 0 < C) (na : 0 ≤ a)
    (rate : 2 + a < p * n) (inc : StrictMono e) (pt : ∀ i, 0 < t i)
    (tails : ∀ i, t i ≤ h i ∧ t i ≤ C * exp (-e i))
    (crit : ∀ i, f 0 (e i) = 0)
    (der : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x)
    (top : ∀ i, ∀ x ∈ Icc (e i) (e (i + n)), |f (n + 1) x| ≤ A * exp (a * e (i + n)))
    (bend : ∀ i, ∃ x ∈ Icc (e i) (e (i + n)), 32 * f 1 x ≤ -(h (i + n)) ^ 2) :
    Summable (fun i => t i ^ p) := by
  refine summable pn (show 0 < 32 * A by positivity) pc na rate inc pt
    (fun i => (tails i).2) ?_
  intro i
  have w := RotationFloorRolle.width inc crit der i n (by positivity) (top i) (bend i)
  rw [← mul_assoc 32 A] at w
  exact (pow_le_pow_left₀ (pt (i + n)).le (tails (i + n)).1 2).trans w

end RotationFloorTail
