module

public import LeanSmallProblems.CHSH.SharedWidth

/-! # Small-width error when the switching pool is restricted

B is twice the maximum cut product within the eligible pool. C is the sum
of half-widths outside the pool. All errors below are in vector units.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Budget

def shift (B C : ℝ) := max 0 ((C-B)/2)

def cost (B C v : ℝ) := √((B+v)^2 + (max 0 (C-v))^2)

def lead (B C : ℝ) := cost B C (shift B C)

variable {B C a d x y v : ℝ}

lemma shift_range (hb : 0 ≤ B) (hc : 0 ≤ C) : 0 ≤ shift B C ∧ shift B C ≤ C/2 :=
  ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩

lemma lead_sq (hb : 0 ≤ B) (hc : 0 ≤ C) :
    lead B C ^ 2 = (B+shift B C)^2 + (C-shift B C)^2 := by
  have h := shift_range hb hc
  unfold lead cost
  rw [max_eq_right (by linarith : 0 ≤ C-shift B C), Real.sq_sqrt (by positivity)]

theorem formula (hb : 0 ≤ B) (hc : 0 ≤ C) :
    lead B C = if C ≤ B then √(B^2+C^2) else (B+C)/√2 := by
  have hl : 0 ≤ lead B C := Real.sqrt_nonneg _
  have hs := lead_sq hb hc
  split
  · rename_i h
    have he : shift B C = 0 := max_eq_left (by linarith)
    rw [he] at hs
    exact (sq_eq_sq₀ hl (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by positivity)]; linarith)
  · rename_i h
    have he : shift B C = (C-B)/2 := max_eq_right (by linarith)
    rw [he] at hs
    apply (sq_eq_sq₀ hl (by positivity : 0 ≤ (B+C)/√2)).mp
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith

lemma best_sq (hb : 0 ≤ B) (hc : 0 ≤ C) (hv : 0 ≤ v) :
    lead B C ^ 2 ≤ (B+v)^2 + (C-v)^2 := by
  rw [lead_sq hb hc]
  rcases le_total C B with h|h
  · rw [show shift B C = 0 from max_eq_left (by linarith)]
    nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]
  · rw [show shift B C = (C-B)/2 from max_eq_right (by linarith)]
    nlinarith [sq_nonneg (2*v+B-C)]

theorem optimum (hb : 0 ≤ B) (hc : 0 ≤ C) :
    IsLeast {d | ∃ v ≥ 0, d = cost B C v} (lead B C) := by
  refine ⟨⟨_,(shift_range hb hc).1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rw [cost, Real.le_sqrt (show 0 ≤ lead B C from Real.sqrt_nonneg _) (by positivity)]
  rcases le_total v C with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    exact best_sq hb hc hv
  · rw [max_eq_left (sub_nonpos.mpr h)]
    nlinarith [best_sq hb hc hc]

lemma size (hb : 0 ≤ B) (hc : 0 ≤ C) :
    B+shift B C ≤ lead B C ∧ 2*C/3 ≤ lead B C := by
  have h := lead_sq hb hc
  have hl : 0 ≤ lead B C := Real.sqrt_nonneg _
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg (C-shift B C)]) hl
  · apply le_of_sq_le_sq _ hl
    nlinarith [sq_nonneg (B+2*shift B C-C), mul_nonneg hb hc]

/-- The component bounds used after the parallelogram identity. -/
theorem lower (hb : 0 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ a) (hs : a + C ≤ 1)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (ht : x ^ 2 + y ^ 2 ≤ d ^ 2)
    (hu : (1 - a) * (B + v) - C ^ 2 / 2 ≤ x) (hw : C - v - C ^ 3 / 6 ≤ y) :
    (1-(a + C))*lead B C ≤ d := by
  have h1 : (1-a)*(B+min v C) ≤ x+C^2/2 := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left v C) (show 0 ≤ 1-a by linarith)]
  have h2 : (1-a)*(C-min v C) ≤ y+C^3/6 := by
    rcases le_total v C with h|h
    · rw [min_eq_left h]; nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
    · rw [min_eq_right h]; simp only [sub_self, mul_zero]; positivity
  have hn : 0 ≤ 1-a := by linarith
  have h3 := pow_le_pow_left₀ (by have := le_min hv hc; positivity) h1 2
  have h4 := pow_le_pow_left₀ (mul_nonneg hn (sub_nonneg.mpr (min_le_right v C))) h2 2
  have h5 := mul_le_mul_of_nonneg_left (best_sq hb hc (le_min hv hc)) (sq_nonneg (1-a))
  have h6 : (1-a)*lead B C ≤ d+C^2/2+C^3/6 := by
    apply le_of_sq_le_sq _ (by positivity)
    have xd : x ≤ d := le_of_sq_le_sq (by linarith [sq_nonneg y]) hd
    have yd : y ≤ d := le_of_sq_le_sq (by linarith [sq_nonneg x]) hd
    linarith [mul_le_mul_of_nonneg_right xd (sq_nonneg C),
      mul_le_mul_of_nonneg_right yd (show 0 ≤ C^3 by positivity), show 0 ≤ C^5 by positivity]
  linarith [mul_le_mul_of_nonneg_left (size hb hc).2 hc,
    mul_le_mul_of_nonneg_left (show C ≤ 1 by linarith) (sq_nonneg C)]

theorem upper (hb : 0 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (h : d ≤ lead B C + C ^ 2 / 2 + a * shift B C + 2 * a * B / 3) :
    d ≤ (1+(a+C))*lead B C := by
  obtain ⟨h1,h2⟩ := size hb hc
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc,
    mul_nonneg ha hb, sq_nonneg C]


open Real
/-- A disk of radius 1-v instead of 1. R and Q give the supporting
unit normal at the closest point of the unit disk. -/
lemma disk_support {r q R Q z u w : ℝ}
    (hr : r ≤ 1) (hq : q ≤ 1) (hr' : 0 ≤ R) (hq' : 0 ≤ Q)
    (er : r = R + z) (eq : q = Q + z) (hh : R ^ 2 + Q ^ 2 = 1)
    (hs : R + Q ≤ 1 + a) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : u ^ 2 + w ^ 2 ≤ (1 - v) ^ 2) (hx : r * cos C - u ≤ x) (hy : q * cos C - w ≤ x) :
    z + (1 - a) * v - C ^ 2 / 2 ≤ x := by
  have hn : 0 < R+Q := by nlinarith
  have hu : R*u+Q*w ≤ 1-v := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith [sq_nonneg (R*w-Q*u), congrArg (fun t : ℝ => t*(u^2+w^2)) hh]
  have hvv : (R+Q)*(1-a)*v ≤ v := by
    have hp : (R+Q)*(1-a) ≤ 1 := by
      rcases le_total a 1 with ha|ha
      · linarith [sq_nonneg a, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ha)]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr ha)]
    exact mul_le_of_le_one_left hv hp
  have ch (p : ℝ) (hp : p ≤ 1) : p - C^2/2 ≤ p*cos C := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := C),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (Real.cos_le_one C))]
  have h1 := mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.mp hx).trans'
    (ch r hr)) hr'
  have h2 := mul_le_mul_of_nonneg_left ((sub_le_iff_le_add.mp hy).trans'
    (ch q hq)) hq'
  apply le_of_mul_le_mul_left _ hn
  linarith [congrArg (fun t : ℝ => R*t) er, congrArg (fun t : ℝ => Q*t) eq]

theorem probe_lower {p q u w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hs : p + q + C ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : u ^ 2 + w ^ 2 ≤ (1 - v) ^ 2)
    (hx : cos (p - q) * cos C - u ≤ x) (hx' : sin (p + q) * cos C - w ≤ x)
    (hy : 0 ≤ y) (hy' : sin C - v ≤ y) (hd' : 0 ≤ d) (ht : x ^ 2 + y ^ 2 ≤ d ^ 2) :
    (1-(p+q+C))*lead (2*p*q) C ≤ d := by
  have hsum : p + q ≤ 1 := by linarith
  have hn := add_nonneg hp hq
  have he : cos (p-q)^2 + sin (p+q)^2 - 1 = sin (2*p) * sin (2*q) := by
    rw [show cos (p-q)^2 = 1 - sin (p-q)^2 by linarith [sin_sq_add_cos_sq (p-q)]]
    rw [sin_add, sin_sub, sin_two_mul, sin_two_mul]
    ring
  have hr : 0 ≤ cos (p-q) := by
    nlinarith [show (p-q)^2 ≤ 1 by nlinarith, Real.one_sub_sq_div_two_le_cos (x := p-q)]
  have hj : 0 ≤ sin (p+q) := by
    nlinarith [Real.sin_ge_sub_cube hn,
      mul_le_mul_of_nonneg_left (show (p+q)^2 ≤ 1 by nlinarith) hn]
  have h1 : 1 ≤ cos (p-q)^2 + sin (p+q)^2 := by
    have h2 : 0 ≤ 1-(p+q)^2 := by nlinarith
    linarith [Width.sine_product hp hq hsum, mul_nonneg (show 0 ≤ 4*p*q by positivity) h2]
  obtain ⟨h0,hg,hf,hj'⟩ := Plane.gap_spec hr hj (cos_le_one _) (sin_le_one _) h1
  have h3 := disk_support (a := p+q) (cos_le_one _) (sin_le_one _) (sub_nonneg.mpr hg)
    (sub_nonneg.mpr hf) (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm hj'
    (by linarith [Real.sin_le hn, cos_le_one (p-q)]) hv hv' hd hx hx'
  apply lower (by positivity) hc hn hs hv hy hd' ht
  · linarith [Width.synchronized_gap hp hq hsum]
  · linarith [Real.sin_ge_sub_cube hc]

end CHSH.Quantum.Shared.Budget
