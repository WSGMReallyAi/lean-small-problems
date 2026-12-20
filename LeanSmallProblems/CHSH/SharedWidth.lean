module

public import LeanSmallProblems.CHSH.SharedAsym
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Width-proportional switching and the balanced cut bound -/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Width
open Real Finset
variable {ι : Type*}

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma scalar_remainder {x : ℝ} (hx : 0 ≤ x) :
    2 - 2*cos x + x^2 - 2*x*sin x ≤ x^4/4 := by
  let f (y : ℝ) := y^4/4 - (2 - 2*cos y + y^2 - 2*y*sin y)
  have hd (y : ℝ) : deriv f y = y*(y^2 + 2*cos y-2) := by
    simp (disch := fun_prop) [f]
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hd]
    rw [interior_Ici] at hy
    exact mul_nonneg (le_of_lt hy) (by linarith [one_sub_sq_div_two_le_cos (x := y)])
  have h := hm (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp [f] at h
  linarith

lemma phase_zero (x : ℝ) : ‖phase x - 1 - (x : ℂ) * Complex.I‖ ≤ x^2/2 := by
  rw [Plane.norm_iff (by positivity)]
  simp only [phase, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
    Complex.one_im, Complex.mul_im, add_zero]
  have h := scalar_remainder (abs_nonneg x)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    linarith [sin_sq_add_cos_sq x]
  · rw [abs_of_nonpos hx, cos_neg, sin_neg] at h
    linarith [sin_sq_add_cos_sq x]

lemma phase_rem (x m : ℝ) :
    ‖phase x - phase m - ((x-m : ℝ) : ℂ) * (phase m * Complex.I)‖ ≤ (x-m)^2/2 := by
  have he : phase m * phase (x-m) = phase x := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hn : ‖phase m‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have eq : phase x - phase m - ((x-m : ℝ) : ℂ) * (phase m * Complex.I) =
      phase m * (phase (x-m) - 1 - ((x-m : ℝ) : ℂ) * Complex.I) := by
    rw [mul_sub, mul_sub, he]
    ring
  rw [eq, norm_mul, hn, one_mul]
  exact phase_zero _

theorem phase_variance (s : Finset ι) (p x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (ht : ∑ i ∈ s, p i = 1) (m : ℝ) (hm : ∑ i ∈ s, p i * x i = m) :
    ‖(∑ i ∈ s, (p i : ℂ) * phase (x i)) - phase m‖ ≤
      ((∑ i ∈ s, p i * x i ^ 2) - m^2) / 2 := by
  have ht' : ∑ i ∈ s, (p i : ℂ) = 1 := by exact_mod_cast ht
  have hm' : ∑ i ∈ s, (p i : ℂ) * ↑(x i - m) = 0 := by
    have hz : ∑ i ∈ s, p i * (x i - m) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, hm, one_mul, sub_self]
    exact_mod_cast hz
  let f (i : ι) := phase (x i) - phase m - ((x i - m : ℝ) : ℂ) * (phase m * Complex.I)
  have eq : (∑ i ∈ s, (p i : ℂ) * f i) = (∑ i ∈ s, (p i : ℂ) * phase (x i)) - phase m := by
    simp only [f, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, ht', hm', one_mul,
      zero_mul, sub_zero]
  rw [← eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, p i * ((x i-m)^2/2) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i hi)]
      exact mul_le_mul_of_nonneg_left (phase_rem _ _) (hp i hi)
    _ = _ := by
      have eq' (i : ι) : p i * ((x i-m)^2/2) =
          (p i * x i ^ 2)/2 - p i * x i * m + p i * (m^2/2) := by ring
      simp only [eq', sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, ht, hm]
      ring

lemma pick_corner {a x : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : |x| ≤ 1) (b : ℝ) :
    ∃ e : ℝ, |e| = 1 ∧ a*x^2 - (b+a*x)^2 ≤ a - (b+a*e)^2 := by
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha'))
    (sub_nonneg.mpr (show x^2 ≤ 1 by nlinarith [abs_le.mp hx]))
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases le_total 0 b with hb|hb
  · exact ⟨-1, by norm_num, by
      linarith [mul_nonneg (mul_nonneg ha hb)
        (show 0 ≤ 1+x by linarith)]⟩
  · exact ⟨1, by norm_num, by
      linarith [mul_nonneg (mul_nonneg ha (neg_nonneg.mpr hb))
        (show 0 ≤ 1-x by linarith)]⟩

theorem round_var (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (hx : ∀ i ∈ s, |x i| ≤ 1) (b : ℝ) :
    ∃ e : ι → ℝ, (∀ i ∈ s, |e i| = 1) ∧
      (∑ i ∈ s, p i * x i ^ 2) - (b + ∑ i ∈ s, p i * x i)^2 ≤
      (∑ i ∈ s, p i) - (b + ∑ i ∈ s, p i * e i)^2 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨x, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨h0,h1⟩ := hp j (mem_insert_self _ _)
    obtain ⟨t,ht,he⟩ := pick_corner h0 h1 (hx j (mem_insert_self _ _))
      (b + ∑ i ∈ s, p i * x i)
    obtain ⟨e,hs,hh⟩ := ih (fun i hi => hp i (mem_insert_of_mem hi))
      (fun i hi => hx i (mem_insert_of_mem hi)) (b+p j*t)
    refine ⟨Function.update e j t, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simpa using ht
      · rw [Function.update_of_ne (show i ≠ j by grind)]; exact hs i hi
    · have eq : (∑ i ∈ s, p i * Function.update e j t i) = ∑ i ∈ s, p i * e i :=
        sum_congr rfl (fun i hi => by rw [Function.update_of_ne (show i ≠ j by grind)])
      rw [sum_insert hj, sum_insert hj, sum_insert hj, sum_insert hj, eq,
        Function.update_self]
      linarith

/-- If all signed partitions have product at most B in probability units,
width-proportional sampling has vector error at most twice B times the
squared total width. -/
theorem balanced (s : Finset ι) (p x : ι → ℝ) (A B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) (hx : ∀ i ∈ s, |x i| ≤ 1)
    (hb : ∀ e : ι → ℝ, (∀ i ∈ s, |e i| = 1) → 1 - (∑ i ∈ s, p i * e i)^2 ≤ 4*B) :
    ‖(∑ i ∈ s, (p i : ℂ) * phase (A*x i)) - phase (∑ i ∈ s, p i * (A*x i))‖ ≤
      2*A^2*B := by
  have h1 (i) (hi : i ∈ s) : p i ≤ 1 := ht ▸ single_le_sum hp hi
  obtain ⟨e,he,hv⟩ := round_var s p x (fun i hi => ⟨hp i hi,h1 i hi⟩) hx 0
  rw [zero_add, zero_add, ht] at hv
  refine (phase_variance s p (fun i => A*x i) hp ht _ rfl).trans ?_
  have e1 : (∑ i ∈ s, p i * (A*x i)) = A * ∑ i ∈ s, p i * x i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : (∑ i ∈ s, p i * (A*x i)^2) = A^2 * ∑ i ∈ s, p i * x i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1,e2]
  linarith [mul_le_mul_of_nonneg_left (hv.trans (hb e he)) (sq_nonneg A)]

lemma sine_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    4*a*b*(1-(a+b)^2) ≤ sin (2*a) * sin (2*b) := by
  have h1 := Real.sin_ge_sub_cube (show 0 ≤ 2*a by positivity)
  have h2 := Real.sin_ge_sub_cube (show 0 ≤ 2*b by positivity)
  have h3 : 2*a - (2*a)^3/6 ≥ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) ha]
  have h4 : 2*b - (2*b)^3/6 ≥ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (show b^2 ≤ 1 by nlinarith) hb]
  apply le_trans _ (mul_le_mul h1 h2 h4 (h3.trans h1))
  ring_nf
  linarith [show 0 ≤ a^3*b by positivity, show 0 ≤ a*b^3 by positivity,
    show 0 ≤ a^2*b^2 by positivity, show 0 ≤ a^3*b^3 by positivity]

/-- Lower bound from synchronizing each of two groups at its endpoints.
The gap is in vector units, i.e., twice the TV distance. -/
theorem synchronized_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    2*a*b*(1-(a+b)) ≤ Plane.gap (cos (a-b)) (sin (a+b)) := by
  have eq : cos (a-b)^2 + sin (a+b)^2 - 1 = sin (2*a) * sin (2*b) := by
    rw [show cos (a-b)^2 = 1 - sin (a-b)^2 by linarith [sin_sq_add_cos_sq (a-b)]]
    rw [sin_add, sin_sub, sin_two_mul, sin_two_mul]
    ring
  have hs := sine_product ha hb hab
  have hc : 0 ≤ cos (a-b) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := a-b)
    nlinarith [show (a-b)^2 ≤ 1 by nlinarith]
  have hq : 0 ≤ sin (a+b) := by
    have hn := add_nonneg ha hb
    have h := Real.sin_ge_sub_cube hn
    nlinarith [mul_le_mul_of_nonneg_left (show (a+b)^2 ≤ 1 by nlinarith) hn]
  have h1 : 1 ≤ cos (a-b)^2 + sin (a+b)^2 := by
    have hh : 0 ≤ 1-(a+b)^2 := by nlinarith
    linarith [mul_nonneg (show 0 ≤ 4*a*b by positivity) hh]
  obtain ⟨h0,_,_,hg⟩ := Plane.gap_spec hc hq (cos_le_one _) (sin_le_one _) h1
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (cos_le_one (a-b))
    (Real.sin_le (add_nonneg ha hb))) h0
  apply le_of_mul_le_mul_right _ (show 0 < 1+(a+b) by positivity)
  linarith [sq_nonneg (Plane.gap (cos (a-b)) (sin (a+b)))]

end CHSH.Quantum.Shared.Width
