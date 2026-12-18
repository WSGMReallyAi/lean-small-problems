module
public import LeanSmallProblems.Calibration

/-! Score aggregation and quantitative equal-cost bounds. See notes/calibration.md. -/
@[expose] public section
noncomputable section
namespace Calibration

variable {b c : Base}

namespace Law
variable (A : Law b)

def scores := Finset.univ.image A.s
def bin (q : ℝ) := Finset.univ.filter (fun i => A.s i = q)
def yes (q : ℝ) := ∑ i ∈ A.bin q, b.m * A.p i
def mass (q : ℝ) := ∑ i ∈ A.bin q, ((1 - b.m) * A.n i + b.m * A.p i)
def residual (q : ℝ) := q * A.mass q - A.yes q
def gap := ∑ q ∈ A.scores, |A.residual q|
def ScoreCal := ∀ q ∈ A.scores, 0 < A.mass q → A.yes q / A.mass q = q

theorem mass_bounds (q : ℝ) : 0 ≤ A.yes q ∧ A.yes q ≤ A.mass q := by
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg b.lo.le (A.pos i),
    Finset.sum_le_sum fun i _ => le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr b.hi.le) (A.neg i))⟩

theorem merged_iff : A.ScoreCal ↔ ∀ q ∈ A.scores, A.residual q = 0 := by
  unfold ScoreCal residual
  constructor
  · intro h q hq
    obtain ⟨hp, ht⟩ := A.mass_bounds q
    rcases (hp.trans ht).eq_or_lt with z | pos
    · rw [← z, show A.yes q = 0 by linarith, mul_zero, sub_self]
    · exact sub_eq_zero.mpr ((div_eq_iff pos.ne').mp (h q hq pos)).symm
  · intro h q hq pos
    exact (div_eq_iff pos.ne').mpr (sub_eq_zero.mp (h q hq)).symm

theorem gap_zero : A.gap = 0 ↔ A.ScoreCal := by
  rw [gap, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _), merged_iff]
  simp only [abs_eq_zero]

theorem residual_sum (q : ℝ) : A.residual q =
    ∑ i ∈ A.bin q, ((1 - b.m) * (A.n i * A.s i) - b.m * (A.p i * (1 - A.s i))) := by
  rw [residual, mass, yes, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]
  ring

theorem score_of_cal (h : A.Cal) : A.ScoreCal := by
  rw [merged_iff]
  intro q _
  rw [residual_sum]
  apply Finset.sum_eq_zero
  intro i _
  linear_combination -h i

theorem distinct_scores (hi : Function.Injective A.s) : A.ScoreCal ↔ A.Cal := by
  refine ⟨fun h i => ?_, A.score_of_cal⟩
  have e := A.merged_iff.mp h (A.s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have f : A.bin (A.s i) = {i} := by ext j; simp [bin, hi.eq_iff]
  symm
  simpa only [residual, mass, yes, f, Finset.sum_singleton, sub_eq_zero] using e

def bias := (1 - b.m) * A.x - b.m * A.y

theorem bias_le : |A.bias| ≤ A.gap := by
  have h : ∑ q ∈ A.scores, A.residual q = A.bias := by
    simp_rw [residual_sum]
    unfold bin scores
    rw [Finset.sum_fiberwise_of_maps_to (g := A.s)
      (fun i hi => Finset.mem_image_of_mem A.s hi), Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [← h]
  exact Finset.abs_sum_le_sum_abs _ _

end Law

variable (A : Law b) (B : Law c)

def budget (w : Policy) :=
  |w.1.eval A - w.2.eval B| + |w.1.a - w.1.d| * A.gap + |w.2.a - w.2.d| * B.gap

theorem reduced_bound (w : Policy) :
    |w.1.k b * A.t - w.2.k c * B.t| ≤ budget A B w := by
  have e : w.1.k b * A.t - w.2.k c * B.t =
      (w.1.eval A - w.2.eval B) - (w.1.a - w.1.d) * A.bias + (w.2.a - w.2.d) * B.bias := by
    unfold Cost.k Cost.eval Law.t Law.bias
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add le_rfl ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left A.bias_le (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left B.bias_le (abs_nonneg _)

theorem eliminate {x y p q r s E F : ℝ} (hq : 0 < q) (hs : 0 < s)
    (h : |p * x - q * y| ≤ E) (g : |r * x - s * y| ≤ F) :
    |p * s - q * r| * |x| ≤ s * E + q * F := by
  rw [← abs_mul, show (p * s - q * r) * x = s * (p * x - q * y) - q * (r * x - s * y) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hq]
  exact add_le_add (mul_le_mul_of_nonneg_left h hs.le) (mul_le_mul_of_nonneg_left g hq.le)

theorem stability (u v : Policy) :
    |det b c u v| * |A.t| ≤ v.2.k c * budget A B u + u.2.k c * budget A B v ∧
    |det b c u v| * |B.t| ≤ v.1.k b * budget A B u + u.1.k b * budget A B v := by
  have h := reduced_bound A B u
  have g := reduced_bound A B v
  refine ⟨eliminate (u.2.k_pos c) (v.2.k_pos c) h g, ?_⟩
  rw [abs_sub_comm] at h g
  rw [det, abs_sub_comm]
  exact eliminate (u.1.k_pos b) (v.1.k_pos b) h g

theorem rate_control (L : Law b) : L.x ≤ |L.t| ∧ L.y ≤ |L.t| := by
  have hx : 0 ≤ L.x := Finset.sum_nonneg fun i _ => mul_nonneg (L.neg i) (L.score i).1
  have hy : 0 ≤ L.y := Finset.sum_nonneg fun i _ =>
    mul_nonneg (L.pos i) (sub_nonneg.mpr (L.score i).2)
  exact ⟨(le_add_of_nonneg_right hy).trans (le_abs_self _),
    (le_add_of_nonneg_left hx).trans (le_abs_self _)⟩

/-- The two residuals have opposite signs and attain both coordinate bounds.
Choose any small positive scale satisfying the two displayed feasibility conditions. -/
theorem sharp (b c : Base) (u v : Policy) (z : ℝ) (hz : 0 < z)
    (hl : (u.2.k c + v.2.k c) * z ≤ 1) (hr : (u.1.k b + v.1.k b) * z ≤ 1) :
    ∃ L : Law b, ∃ R : Law c, L.Cal ∧ R.Cal ∧
      L.t = (u.2.k c + v.2.k c) * z ∧ R.t = (u.1.k b + v.1.k b) * z ∧
      u.1.eval L - u.2.eval R = det b c u v * z ∧
      v.1.eval L - v.2.eval R = -(det b c u v * z) := by
  have lp := mul_pos (add_pos (u.2.k_pos c) (v.2.k_pos c)) hz
  have rp := mul_pos (add_pos (u.1.k_pos b) (v.1.k_pos b)) hz
  refine ⟨mix b _ lp.le hl, mix c _ rp.le hr, mix_cal, mix_cal, mix_t, mix_t, ?_, ?_⟩
  all_goals
    rw [Cost.factor _ mix_cal, Cost.factor _ mix_cal, mix_t, mix_t, det]
    ring

/-- Row-major entries of the matrix in S5.2, scaled by the common denominator. -/
def scaled (b c : Base) (u v : Policy) : List ℝ :=
  [1, -b.m/(1-b.m), 0, 0, 0, 0, 1, -c.m/(1-c.m),
   u.1.a, u.1.d, -u.2.a, -u.2.d, v.1.a, v.1.d, -v.2.a, -v.2.d].map (6 * ·)

theorem rational_matrix :
    scaled first second U V =
      [6, -3, 0, 0, 0, 0, 6, -12, 6, 6, -6, -6, 10, 4, -8, -2] := by
  norm_num [scaled, first, second, U, V, plain, tilted]

/-- No finite real L can control even the first false positive rate at zero tolerance.
The unrestricted distinction and matrix certificate are separate conjuncts/lemmas. -/
theorem theorem9_zero :
    (∃ X : Law first, ∃ Y : Law second, Equal U X Y ∧ ¬ Equal V X Y) ∧
    (∃ X : Law first, ∃ Y : Law second, X.gap = 0 ∧ Y.gap = 0 ∧
      Equal U X Y ∧ Equal V X Y ∧ ∀ K : ℝ,
        ¬ X.x ≤ K * max (max (2 * 0 / (1 - first.m)) (2 * 0 / (1 - second.m))) 0) := by
  refine ⟨wide_counterexample.2.1, constant first _ first.lo.le first.hi.le,
    constant second _ second.lo.le second.hi.le,
    (Law.gap_zero _).mpr (Law.score_of_cal _ (constant_cal _)),
    (Law.gap_zero _).mpr (Law.score_of_cal _ (constant_cal _)), ?_⟩
  norm_num [Equal, U, V, Cost.eval, constant_x, constant_y, plain, tilted, first, second]

theorem of_score {L : Law b} (h : L.ScoreCal) :
    L.x = b.m * L.t ∧ L.y = (1 - b.m) * L.t := by
  have he := L.bias_le
  rw [L.gap_zero.mpr h, abs_nonpos_iff] at he
  unfold Law.bias at he
  unfold Law.t
  constructor <;> linarith

theorem score_factor {L : Law b} (h : L.ScoreCal) (w : Cost) :
    w.eval L = w.k b * L.t := by
  unfold Cost.eval Cost.k
  rw [(of_score h).1, (of_score h).2]
  ring

/-- A nonzero two-by-two minor is equivalent to universal perfection.
The group set is finite and nonempty, and there is at least one policy.
Calibration is assessed after coalescing equal scores. -/
theorem many {I J : Type} [Finite I] (i₀ : I) (j₀ : J)
    (m : I → Base) (w : I → J → Cost) :
    (∀ L : (i : I) → Law (m i), (∀ i, (L i).ScoreCal) →
      (∀ i k j, (w i j).eval (L i) = (w k j).eval (L k)) →
      ∀ i, (L i).Perfect) ↔
    ∃ i k j l, det (m i) (m k) (w i j, w k j) (w i l, w k l) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite I
  let a := fun i j => (w i j).k (m i)
  have pos : ∀ i j, 0 < a i j := fun i j => (w i j).k_pos _
  constructor
  · intro hall
    by_contra hn
    obtain ⟨o, _, ho⟩ := Finset.univ.exists_min_image (fun i => a i j₀)
      ⟨i₀, Finset.mem_univ _⟩
    have hp := fun i => div_pos (pos o j₀) (pos i j₀)
    have hu : ∀ i, a o j₀ / a i j₀ ≤ 1 :=
      fun i => (div_le_one (pos i j₀)).mpr (ho i (Finset.mem_univ _))
    let L := fun i => mix (m i) _ (hp i).le (hu i)
    have hc : ∀ i, (L i).ScoreCal := fun i => Law.score_of_cal _ mix_cal
    have eq : ∀ i j, (w i j).eval (L i) = a o j := by
      intro i j
      rw [score_factor (hc i), show (L i).t = _ from mix_t]
      change a i j * (a o j₀ / a i j₀) = a o j
      rw [← mul_div_assoc, div_eq_iff (pos i j₀).ne']
      have hz : det (m i) (m o) (w i j, w o j) (w i j₀, w o j₀) = 0 := by
        by_contra ne
        exact hn ⟨i, o, j, j₀, ne⟩
      exact sub_eq_zero.mp hz
    obtain ⟨hx, hy⟩ := hall L hc (fun i k j => (eq i j).trans (eq k j).symm) o
    have ht : (L o).t = 0 := by rw [Law.t, hx, hy, add_zero]
    exact (hp o).ne' ((show (L o).t = a o j₀ / a o j₀ from mix_t).symm.trans ht)
  · rintro ⟨i, k, j, l, ne⟩ L hc eq r
    have e : ∀ p q s, a p s * (L p).t = a q s * (L q).t := by
      intro p q s
      simpa only [score_factor (hc p), score_factor (hc q)] using eq p q s
    have z : (a i j * a k l - a k j * a i l) * (L i).t = 0 := by
      linear_combination a k l * e i k j - a k j * e i k l
    have zi := (mul_eq_zero.mp z).resolve_left ne
    have er := e r i j
    rw [zi, mul_zero] at er
    have zr := (mul_eq_zero.mp er).resolve_left (pos r j).ne'
    simpa [Law.Perfect, zr] using of_score (hc r)

/-- Optimal coefficient for the first group's total error, in the max norm
on parity defects. Swapping groups gives the second coefficient. -/
theorem optimal (b c : Base) (u v : Policy) (K : ℝ) :
    (∀ L : Law b, ∀ R : Law c, L.ScoreCal → R.ScoreCal →
      |L.t| ≤ K * max |u.1.eval L - u.2.eval R| |v.1.eval L - v.2.eval R|) ↔
    u.2.k c + v.2.k c ≤ K * |det b c u v| := by
  have hp := add_pos (u.2.k_pos c) (v.2.k_pos c)
  have hq := add_pos (u.1.k_pos b) (v.1.k_pos b)
  constructor
  · intro h
    let d := u.2.k c + v.2.k c + (u.1.k b + v.1.k b)
    have hd : 0 < d := add_pos hp hq
    have hz := one_div_pos.mpr hd
    obtain ⟨L, R, hl, hr, lt, _, e, f⟩ := sharp b c u v _ hz
      (by rw [← div_eq_mul_one_div]; exact (div_le_one hd).mpr (le_add_of_nonneg_right hq.le))
      (by rw [← div_eq_mul_one_div]; exact (div_le_one hd).mpr (le_add_of_nonneg_left hp.le))
    have t := h L R (L.score_of_cal hl) (R.score_of_cal hr)
    rw [lt, abs_of_pos (mul_pos hp hz), e, f, abs_neg, max_self, abs_mul, abs_of_pos hz,
      ← mul_assoc] at t
    exact le_of_mul_le_mul_right t hz
  · intro hk L R hl hr
    have hd : 0 < |det b c u v| := by
      rcases (abs_nonneg (det b c u v)).eq_or_lt with he | he
      · rw [← he, mul_zero] at hk
        exact False.elim ((not_lt_of_ge hk) hp)
      · exact he
    have t := (stability L R u v).1
    simp only [budget, L.gap_zero.mpr hl, R.gap_zero.mpr hr, mul_zero, add_zero] at t
    let e := max |u.1.eval L - u.2.eval R| |v.1.eval L - v.2.eval R|
    apply le_of_mul_le_mul_left _ hd
    refine t.trans ?_
    calc
      _ ≤ v.2.k c * e + u.2.k c * e := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (v.2.k_pos c).le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (u.2.k_pos c).le)
      _ = (u.2.k c + v.2.k c) * e := by ring
      _ ≤ K * |det b c u v| * e := mul_le_mul_of_nonneg_right hk
        ((abs_nonneg _).trans (le_max_left _ _))
      _ = _ := by unfold e; ring


/-- The two-group criterion using score-level calibration with arbitrary ties. -/
theorem score_criterion (b c : Base) (u v : Policy) :
    (∀ X : Law b, ∀ Y : Law c, X.ScoreCal → Y.ScoreCal → Equal u X Y → Equal v X Y →
      X.Perfect ∧ Y.Perfect) ↔ det b c u v ≠ 0 := by
  constructor
  · exact fun h => (criterion b c u v).mp fun X Y f g =>
      h X Y (X.score_of_cal f) (Y.score_of_cal g)
  · intro hd X Y f g hu hv
    rw [Equal, score_factor f, score_factor g] at hu hv
    have e : det b c u v * X.t = 0 := by
      unfold det
      linear_combination v.2.k c * hu - u.2.k c * hv
    have x := (mul_eq_zero.mp e).resolve_left hd
    rw [x, mul_zero] at hu
    have y := (mul_eq_zero.mp hu.symm).resolve_left (u.2.k_pos c).ne'
    exact ⟨by simpa [Law.Perfect, x] using of_score f,
      by simpa [Law.Perfect, y] using of_score g⟩

/-- Inequivalence witnessed after grouping identical scores suffices. -/
theorem score_narrow {u v : Policy} (h : A.ScoreCal) (g : B.ScoreCal)
    (hu : Equal u A B) (hv : Equal v A B)
    (diff : ∃ X : Law b, ∃ Y : Law c, X.ScoreCal ∧ Y.ScoreCal ∧ ¬ (Equal u X Y ↔ Equal v X Y)) :
    A.Perfect ∧ B.Perfect := by
  refine (score_criterion b c u v).mpr ?_ A B h g hu hv
  intro hd
  obtain ⟨X,Y,f,k,ne⟩ := diff
  apply ne
  simp only [Equal, score_factor f, score_factor k]
  unfold det at hd
  constructor
  · intro e
    apply mul_left_cancel₀ (u.1.k_pos b).ne'
    linear_combination v.1.k b * e - Y.t * hd
  · intro e
    apply mul_left_cancel₀ (v.1.k_pos b).ne'
    linear_combination u.1.k b * e + Y.t * hd
end Calibration
