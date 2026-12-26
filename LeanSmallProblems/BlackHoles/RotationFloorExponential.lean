module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic

/-! # Long exponential pieces have sharp transport up to a bounded factor
On each core the reference angle is arcsin(w/V), V = 2 sqrt(phi),
and V' = -V/2. No asymptotic expansion of the angle is needed.
-/
@[expose] public section
noncomputable section
namespace RotationFloorExponential
open Set Real

theorem angle {w V : ℝ → ℝ} {x q : ℝ} (v : 0 < V x)
    (p : 0 < q) (pw : 0 ≤ w x)
    (shell : w x ^ 2 + q ^ 2 = V x ^ 2)
    (dw : HasDerivAt w (-q / 2) x) (dv : HasDerivAt V (-V x / 2) x) :
    HasDerivAt (fun y => arcsin (w y / V y)) (w x / (2 * q) - 1 / 2) x := by
  have low : -1 < w x / V x := by rw [lt_div_iff₀ v]; linarith
  have hi : w x / V x < 1 := (div_lt_one v).mpr (by nlinarith)
  have root : √(1 - (w x / V x) ^ 2) = q / V x := by
    refine (sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr ?_
    rw [div_pow, div_pow]
    field_simp
    linarith
  convert (hasDerivAt_arcsin low.ne' hi.ne).comp x (dw.div dv v.ne') using 1
  · rfl
  rw [root]
  field_simp
  ring

theorem slope {u w p q : ℝ} (d : 0 < w - u) (pu : 0 ≤ u)
    (pq : 0 < q) (pp : 0 ≤ p) (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) :
    (p - q) / 2 / (w - u) ≤ w / (2 * q) := by
  have h : q ≤ p := by nlinarith
  have eq : (p - q) * (p + q) = (w - u) * (w + u) := by nlinarith
  have t : 0 < p + q := by positivity
  rw [show (p - q) / 2 / (w - u) = (w + u) / (2 * (p + q)) by field_simp; linarith]
  field_simp
  nlinarith

theorem core {D v θ z : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (cd : ContinuousOn D (Icc a b)) (ct : ContinuousOn θ (Icc a b))
    (pd : ∀ x ∈ Icc a b, 0 < D x)
    (dd : ∀ x ∈ Ioo a b, HasDerivAt D (v x) x)
    (dt : ∀ x ∈ Ioo a b, HasDerivAt θ (z x - 1 / 2) x)
    (upper : ∀ x ∈ Ioo a b, v x / D x ≤ z x) :
    log (D b) - log (D a) ≤ (b - a) / 2 + θ b - θ a := by
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope
    (fun t => log (D t) - θ t) (fun t => v t / D t - (z t - 1 / 2)) ab
    ((cd.log (fun t ht => (pd t ht).ne')).sub ct)
    (fun t ht => ((dd t ht).log (pd t (Ioo_subset_Icc_self ht)).ne').sub (dt t ht))
  have h : v x / D x - (z x - 1 / 2) ≤ 1 / 2 := by linarith [upper x hx]
  rw [eq, div_le_iff₀ (sub_pos.mpr ab)] at h
  linarith

/-- A uniform loss per junction still allows supercritical divergence
when the number of junctions is sublinear in scalar distance. -/
theorem lower {g D H e c n b : ℝ} (pg : 0 < g) (_pd : 0 < D) (_ph : 0 < H)
    (terminal : log H - c ≤ log D) (height : -e / 2 - c * n ≤ log H)
    (prop : log D - log g ≤ e / 2 + c * n)
    (long : c * (2 * n + 1) ≤ (2 * b - 1) * e) :
    exp (-(2 * b) * e) ≤ g := by
  rw [← log_le_log_iff (exp_pos _) pg, log_exp]
  nlinarith

end RotationFloorExponential
