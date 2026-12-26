module
public import LeanSmallProblems.BlackHoles.RotationFloorSeparation

/-! # Entire groups of ordered zero trajectories
Secants of the backward transfer are ordered on the attained data.
No continuation of the transfer through a turning point is assumed.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSecants
open Set Real

theorem localRate {u w q p : ℝ} (d : u < w) (v : 0 < p + q)
    (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) :
    (p - q) / 2 / (w - u) = (w + u) / (2 * (p + q)) := by
  have h := sub_pos.mpr d
  field_simp
  nlinarith

theorem ordered {u v w p q r : ℝ} (pu : 0 ≤ u) (h : u < v) (k : v < w)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 ≤ r)
    (uv : v ^ 2 + q ^ 2 = u ^ 2 + p ^ 2)
    (vw : w ^ 2 + r ^ 2 = v ^ 2 + q ^ 2) :
    (p - q) / 2 / (v - u) ≤ (q - r) / 2 / (w - v) := by
  have a : r ≤ p := by nlinarith
  have l := add_pos pp pq
  have t := add_pos_of_pos_of_nonneg pq pr
  rw [localRate h l uv, localRate k t vw, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add_right a q)
    (show 0 ≤ v + u by linarith), mul_le_mul_of_nonneg_right
      (show v + u ≤ w + v by linarith) l.le]

/-- Consecutive secants of the transfer from b back to a. -/
theorem concavity {D E d f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (cd : ContinuousOn D (Icc a b)) (ce : ContinuousOn E (Icc a b))
    (pd : ∀ x ∈ Icc a b, 0 < D x) (pe : ∀ x ∈ Icc a b, 0 < E x)
    (dd : ∀ x ∈ Ioo a b, HasDerivAt D (d x) x)
    (de : ∀ x ∈ Ioo a b, HasDerivAt E (f x) x)
    (order : ∀ x ∈ Ioo a b, f x / E x ≤ d x / D x) :
    D a / D b ≤ E a / E b := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun y => log (D y) - log (E y)) (fun y => d y / D y - f y / E y) ab
    ((cd.log (fun y hy => (pd y hy).ne')).sub (ce.log (fun y hy => (pe y hy).ne')))
    (fun y hy => ((dd y hy).log (pd y (Ioo_subset_Icc_self hy)).ne').sub
      ((de y hy).log (pe y (Ioo_subset_Icc_self hy)).ne'))
  have h := sub_nonneg.mpr (order x hx)
  rw [eq, le_div_iff₀ (sub_pos.mpr ab)] at h
  have l := left_mem_Icc.mpr ab.le
  have r := right_mem_Icc.mpr ab.le
  apply (log_le_log_iff (div_pos (pd a l) (pd b r)) (div_pos (pe a l) (pe b r))).mp
  rw [log_div (pd a l).ne' (pd b r).ne', log_div (pe a l).ne' (pe b r).ne']
  linarith

theorem compose {D S : ℕ → ℝ} {x : ℕ → ℝ} (step : ∀ i,
    D i / S i ≤ D (i + 1) / S (i + 1) * exp (x i - x (i + 1))) (n : ℕ) :
    D 0 / S 0 ≤ D n / S n * exp (x 0 - x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    apply (mul_le_mul_of_nonneg_right (step n) (exp_pos _).le).trans_eq
    rw [mul_assoc, ← exp_add]
    ring_nf

theorem noSwitch {turn exit : Set ℝ} {a b : ℝ} (_ab : a < b)
    (ot : IsOpen turn) (oe : IsOpen exit)
    (apart : Disjoint turn exit) (cover : Ioo a b ⊆ turn ∪ exit)
    (start : (Ioo a b ∩ exit).Nonempty) :
    Ioo a b ⊆ exit := by
  intro x hx
  rcases cover hx with t | e
  · obtain ⟨y,_,ht⟩ := isPreconnected_Ioo turn exit ot oe cover ⟨x,hx,t⟩ start
    exact (Set.disjoint_left.mp apart ht.1 ht.2).elim
  · exact e

end RotationFloorSecants
