module

public import LeanSmallProblems.TopKVoting.Heavy

/-! # Optimizing one distinguished atom and a diffuse remainder -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace TopKVoting.Atom
open Heavy

variable {y z a : ℝ}

def den (y z : ℝ) := 1 + 2*y - y*z + y*z^2 + z^3

lemma positive (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : z ≤ 1) : 0 < den y z := by
  unfold den
  nlinarith [mul_nonneg hy (sq_nonneg z),pow_nonneg hz 3]

/-- p, e, q, r stand for atom-block, atom alone, block-atom, block alone.
Unused mass omits both. The three constraints are the atom, diffuse and
ordinary candidate gains. -/
theorem upper (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : z ≤ 1)
    {p e q r g : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hb : 0 < 1 - z * (p + e))
    (h₁ : g ≤ (1 - z) * (1 - (p + e)))
    (h₂ : 2 * g ≤ 2 - (1 - z) * p - (1 + z) * (q + r))
    (h₃ : g ≤ 1 - y + y * (p + q + z * e + (1 - z) * r)) :
    1+2*g/(1-z*(p+e)) ≤ bound y z := by
  have hs : (1+z+2*y)*g ≤ 1+z+y-y*z+2*y*z*(p+e) := by
    linear_combination y*h₂ + (1+z)*h₃ + mul_nonneg (mul_nonneg (mul_nonneg hy hz) he)
      (sub_nonneg.mpr hu) +
      mul_nonneg (mul_nonneg (mul_nonneg hy hz) hr) (show 0 ≤ 1+z by positivity)
  have ha : 0 ≤ z*(3*y+z+1-y*z) := mul_nonneg hz (by nlinarith)
  unfold bound
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ hb (positive hy hz hu)).mpr
  unfold den
  linear_combination 2*(z*(3*y+z+1-y*z))*h₁ + 2*(1-z)^2*hs

def station (y a : ℝ) := y-(2+6*y)*a+(y-3)*a^2+a^4

theorem root (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1/8 ∧ a^2+(1+y)*a ≤ y ∧ station y a = 0 := by
  let b := min (1/8 : ℝ) (y/2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1/8 := min_le_left _ _
  have hb'' : b ≤ y/2 := min_le_right _ _
  have hn : station y b ≤ 0 := by
    have ht : y-(2+6*y)*b ≤ 0 := by
      unfold b
      rcases le_total (1/8 : ℝ) (y/2) with h|h
      · rw [min_eq_left h]; linarith
      rw [min_eq_right h]; nlinarith
    have hbs : b^2 ≤ 1 := by nlinarith
    unfold station
    nlinarith [mul_le_mul_of_nonneg_right hy' (sq_nonneg b),
      mul_le_mul_of_nonneg_left hbs (sq_nonneg b)]
  obtain ⟨a,⟨ha,hab⟩,h⟩ := intermediate_value_Icc' hb
    (show ContinuousOn (station y) _ by unfold station; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (station y b) (station y 0) from by
      exact ⟨hn,by simpa [station] using hy.le⟩)
  refine ⟨a,ha,hab.trans hb',?_,h⟩
  nlinarith [mul_le_mul_of_nonneg_left (hab.trans hb') ha,
    mul_le_mul_of_nonneg_left (hab.trans hb') hy.le]

theorem optimal (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : station y a = 0)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : bound y z ≤ bound y a := by
  have ht : 0 ≤ 1+3*y+2*a+z-a*y-a^2*z-a^3 := by
    have he : a^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he hz, mul_le_mul_of_nonneg_right he ha]
  unfold bound
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ (positive hy hz hz') (positive hy ha ha')).mpr
  unfold den
  unfold station at h
  linear_combination 2*(1+y)*(z-a)^2*ht + 2*(1+y)*(z-a)*h

lemma compare (hy : 0 ≤ y) (hy' : y ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1 / 8) :
    bound 1 a ≤ bound y (y*a) := by
  have ht : 0 ≤ 1-a-2*y*a+a^3+3*a^2+2*y*a^3+8*y*a^2+
      y^2*a^2*(5+a-a^2-a^3) := by
    have he : 0 ≤ 5+a-a^2-a^3 := by
      nlinarith [mul_le_mul_of_nonneg_left ha' (sq_nonneg a)]
    have hf : 0 ≤ 1-a-2*y*a := by nlinarith
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) he)
  unfold bound
  apply add_le_add le_rfl
  apply (div_le_div_iff₀ (positive (y := 1) (by norm_num) ha (by linarith)) (positive hy
    (mul_nonneg hy ha) (by nlinarith))).mpr
  unfold den
  linear_combination 2*(1-y)*ht

variable {k n : ℕ} [NeZero n]

theorem maximum (hk : 1 ≤ k) (hkn : k < n) (h : y = (k : ℝ) / n) :
    ∃ a : ℝ, 0 ≤ a ∧ a^2+(1+y)*a ≤ y ∧ station y a = 0 ∧
      (∀ z, 0 ≤ z → z ≤ 1 → bound y z ≤ bound y a) ∧
      ENNReal.ofReal (bound y a) ≤ Scale.envelope true k n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hy : 0 < y := h.symm ▸ div_pos (Nat.cast_pos.mpr hk) hn
  have hy' : y ≤ 1 := by rw [h]; exact (div_le_one hn).mpr (by exact_mod_cast hkn.le)
  obtain ⟨a,ha,ha',he,hr⟩ := root hy hy'
  exact ⟨a,ha,he,hr,fun _ => optimal hy.le ha (by linarith) hr,curve hk hkn y a h ha he⟩

theorem uniform (hk : 1 ≤ k) (hkn : k < n) (ha : 0 ≤ a) (ha' : a ≤ 1 / 8) :
    ENNReal.ofReal (bound 1 a) ≤ Scale.envelope true k n := by
  let y := (k : ℝ)/n
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn.le)
  apply le_trans (ENNReal.ofReal_le_ofReal (compare hy hy' ha ha'))
  apply curve hk hkn y (y*a) rfl (by positivity)
  have hya : y*a ≤ y/8 := by nlinarith
  nlinarith [mul_nonneg hy ha, mul_le_mul_of_nonneg_left hya (mul_nonneg hy ha)]

theorem right_lower (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal 2.3612694625 ≤ Scale.envelope true k n := by
  apply le_trans _ (uniform hk hkn (by norm_num : (0:ℝ) ≤ 0.121346) (by norm_num))
  exact ENNReal.ofReal_le_ofReal (by norm_num [bound])


/-! The next statements concern the three losses in the limiting cyclic
construction. Realization by finite ballot profiles is a separate step. -/

def third := 2 * Real.sqrt 3 / 3 - 1

lemma third_spec : 0 < third ∧ third < 1 / 3 ∧ 3 * third ^ 2 + 6 * third = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h' := Real.sqrt_nonneg 3
  unfold third
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- At reporting fraction tending to one, these three constraints alone
give a sharp upper bound for the cyclic three-atom ansatz. -/
theorem cyclic_upper {t g : ℝ} (ht : t ≤ 1) (hz : z ≤ 1 / 3) (hn : 0 ≤ z)
    (ho : g ≤ t) (hh : 3 * g ≤ 3 - 3 * z - t)
    (hb : 2 * g ≤ 2 - (1 + z) * t) :
    1 + 2 * g / (1 - t * z) ≤ 1 + 4 / (3 - third) := by
  obtain ⟨h,h',he⟩ := third_spec
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by nlinarith : 0 < 1 - t * z) (by linarith : 0 < 3 - third)]
  by_cases hg : g ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hg (show 0 ≤ 3 - third by linarith)]
  rcases le_total z third with hl|hl
  · have hz1 : 0 ≤ 1 - z := by linarith
    linear_combination 2 * (1 - z) * ho + 2 * hb + 2 * mul_le_mul_of_nonneg_left hl
      (le_of_not_ge hg)
  have hp : 0 ≤ 3 - 7 * third := by linarith
  have hp' : 0 ≤ (1 + 3 * third) * (z - third) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  linear_combination (3 - 7 * third) / 2 * ho + (3 + third) / 2 * hh +
    4 * mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl) + hp' / 2 - he / 2

/-- The atom, block and ordinary losses are equal at this feasible point. -/
theorem cyclic_value :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 3 * t = 3 - 3 * third - t ∧
      2 * t = 2 - (1 + third) * t ∧
      1 + 2 * t / (1 - t * third) = (23 + 2 * Real.sqrt 3) / 11 ∧
      1 + 2 * t / (1 - t * third) = 1 + 4 / (3 - third) := by
  obtain ⟨h,h',he⟩ := third_spec
  let t := 2 / (3 + third)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < 3 + third)).mpr (by linarith)
  have h₁ : t * (3 + third) = 2 := div_mul_cancel₀ _ (by linarith)
  have h₂ : 3 * t = 3 - 3 * third - t := by
    apply mul_right_cancel₀ (show 3 + third ≠ 0 by linarith)
    linarith
  have hv : 1 + 2 * t / (1 - t * third) = 1 + 4 / (3 - third) := by
    congr 1
    rw [div_eq_div_iff (by nlinarith : 1 - t * third ≠ 0) (by linarith : 3 - third ≠ 0)]
    linarith
  refine ⟨t,ht,ht',h₂,by linarith,?_,hv⟩
  rw [hv,← eq_sub_iff_add_eq',div_eq_iff (by linarith : 3 - third ≠ 0)]
  unfold third
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end TopKVoting.Atom
