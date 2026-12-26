module
public import LeanSmallProblems.CHSH.SharedExactMenu

/-! # Binary partner menus: scalar components of the row and rank arguments

The finite-dimensional LP, cube geometry and physical realizations are
in the accompanying note. No Bell classification is assumed as an axiom.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.BinaryMenu

/-- A binary context of TV at most one half can allocate r units to the
marginal of the other party at no extra cost. -/
theorem allocate {a t r u v z : ℝ} (ra : r ≤ a) (rt : r ≤ t) (hr : 0 ≤ r)
    (hu : u ≤ 1) (hz : z ≤ 1) (hc : u + v + z ≤ 2) :
    a*u + r*v + t*z ≤ a + t := by
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ra),
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr rt), mul_le_mul_of_nonneg_left hc hr]

/-- Cost associated with a cut is submodular on two overlapping sets.
The three real masses are the intersection and the two differences. -/
theorem cap_submod (a x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min a x + min a (x+y+z) ≤ min a (x+y) + min a (x+z) := by
  grind

/-- Tight cuts force the corresponding submodularity defect to vanish. -/
theorem tight_cuts {i u s t e : ℝ} (hi : i ≤ e) (hu : u ≤ e)
    (hs : s = e) (ht : t = e) (h : s + t ≤ i + u) :
    i = e ∧ u = e ∧ s + t = i + u := by
  constructor
  · linarith
  constructor <;> linarith

/-- Peel a positivity inequality off a row. The sign of t has already
been absorbed into the binary letter. -/
theorem peel (a t x l : ℝ) (hl : 0 ≤ l) (h : 2 * l ≤ a + t + x)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |a + t*s + x| = |(a-l) + (t-l)*s + x| + l * (1+s) := by
  rcases hs with rfl|rfl
  · rw [abs_of_nonneg (by linarith : 0 ≤ a + t*1 + x),
      abs_of_nonneg (by linarith : 0 ≤ a-l + (t-l)*1 + x)]
    ring
  · rw [show a-l + (t-l)*(-1) + x = a + t*(-1) + x by ring]
    ring

theorem peel_capacity {a t l : ℝ} (r : ℝ) (hle : r ≤ l) :
    min a t - l ≤ min (a-l) (t-r) := by
  grind

/-- The extra cost of the new marginal cannot exceed the removed cost. -/
theorem peel_cost {l b b' c c' e : ℝ} (hb : b' ≤ b + l)
    (hc : c - l ≤ c') (h : b - c ≤ e) : b' - c' ≤ e + 2*l := by
  linarith

theorem two_largest {a p q rest : ℝ} (h : a + p ≤ q + rest) (h' : a + q ≤ p + rest) :
    a ≤ rest := by linarith

/-- Comparison on two opposite choices of complementary signs. -/
theorem opposite_bound (a u v : ℝ) :
    (|a+u+v| + |a+u-v|) - (|a-u+v| + |a-u-v|) ≤ 4 * min |a| |u| := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  have aux (s t : ℝ) : |s+t| ≤ 2*|s| + |s-t| := by
    have h := abs_add_le (s+s) (-(s-t))
    rw [abs_neg, show s+s + -(s-t) = s+t by ring] at h
    linarith [abs_add_le s s]
  apply le_min
  · have h := aux a (u+v)
    have k := aux a (u-v)
    rw [← add_assoc, show a-(u+v) = a-u-v by ring] at h
    rw [show a+(u-v) = a+u-v by ring, show a-(u-v) = a-u+v by ring] at k
    linarith
  · have h := aux u (a+v)
    have k := aux u (a-v)
    rw [show u+(a+v) = a+u+v by ring, show u-(a+v) = -(a-u+v) by ring, abs_neg] at h
    rw [show u+(a-v) = a+u-v by ring, show u-(a-v) = -(a-u-v) by ring, abs_neg] at k
    linarith

theorem rank_budget (d : ℕ) (hd : 3 ≤ d) : d + 1 ≤ 2^(d-1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [show d+1-1 = d-1+1 by omega, pow_succ]
    omega

/-- A reward of linear size for both signs, dominated by quadratic
loss for every small real perturbation, must vanish. -/
theorem tilt {u c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, |t| ≤ 1 → t*u ≤ c*t^2) : u = 0 := by
  have bound : |u| ≤ c := by
    rw [abs_le]
    constructor <;> linarith [h 1 (by norm_num), h (-1) (by norm_num)]
  let t := u / (c+1)
  have ht : t*(c+1) = u := div_mul_cancel₀ _ (by positivity)
  have small : |t| ≤ 1 := by
    unfold t
    rw [abs_div, abs_of_pos (by positivity : 0 < c+1), div_le_iff₀ (by positivity)]
    linarith
  have ht0 : t = 0 := by
    nlinarith [h t small, congrArg (fun x : ℝ => t*x) ht, sq_nonneg t]
  rwa [ht0, zero_mul, eq_comm] at ht

end CHSH.Quantum.Shared.BinaryMenu
