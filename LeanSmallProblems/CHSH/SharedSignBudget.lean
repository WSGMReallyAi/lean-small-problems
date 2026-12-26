module
public import LeanSmallProblems.CHSH.SharedSignRigidity

/-! # Origin chord estimates and the exact retention factor

The hypotheses use the endpoint probabilities of a sign simplex.  The
bounds hold for arbitrary positive endpoints, without enumeration of the
vertices of a cube. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignSection

def cap (a : ℝ) : ℝ := 2 / (1 - a)

def width (m : ℕ) : ℝ := ((m : ℝ) + 1) / (m - 1)

def factor (p q : ℕ) (τ : ℝ) : ℝ :=
  (width p + width q) / (width p + width q + 2 * τ)

theorem cap_gt {a : ℝ} (ha : 0 < a) (hl : a < 1) : 2 < cap a := by
  rw [cap, lt_div_iff₀ (sub_pos.mpr hl)]
  linarith

variable {I J : Type*} [Fintype I] [DecidableEq I]

structure Ends (I J : Type*) [Fintype I] [DecidableEq I] where
  cut : J → Finset I
  s : I → ℝ
  t : I → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  a1 : a < 1
  b1 : b < 1
  hs : ∀ i, 0 ≤ s i
  ht : ∀ i, 0 ≤ t i
  ss : ∑ i, s i = 1
  st : ∑ i, t i = 1
  zs : ∃ i, s i = 0
  zt : ∃ i, t i = 0
  covered : ∀ i, 0 < s i + t i
  scm : ∀ j, ∑ i ∈ cut j, s i = (1 - a) / 2
  tcm : ∀ j, ∑ i ∈ (cut j)ᶜ, t i = (1 - b) / 2
  neg : ∀ i, ∃ j, i ∈ cut j
  pos : ∀ i, ∃ j, i ∉ cut j

variable (e : Ends I J)

def normalized : Section I J where
  cut := e.cut
  u i := cap e.a * e.s i
  v i := cap e.b * e.t i
  hu i := mul_nonneg (by linarith [cap_gt e.ha e.a1]) (e.hs i)
  hv i := mul_nonneg (by linarith [cap_gt e.hb e.b1]) (e.ht i)
  covered i := by
    linarith [mul_le_mul_of_nonneg_right (cap_gt e.ha e.a1).le (e.hs i),
      mul_le_mul_of_nonneg_right (cap_gt e.hb e.b1).le (e.ht i), e.covered i]
  uz := by obtain ⟨i, hi⟩ := e.zs; exact ⟨i, by rw [hi, mul_zero]⟩
  vz := by obtain ⟨i, hi⟩ := e.zt; exact ⟨i, by rw [hi, mul_zero]⟩
  ut := by rw [← mul_sum, e.ss, mul_one]; exact cap_gt e.ha e.a1
  vt := by rw [← mul_sum, e.st, mul_one]; exact cap_gt e.hb e.b1
  uneg j := by
    rw [← mul_sum, e.scm, cap]
    field_simp [(sub_pos.mpr e.a1).ne']
  vpos j := by
    rw [← mul_sum, e.tcm, cap]
    field_simp [(sub_pos.mpr e.b1).ne']
  neg := e.neg
  pos := e.pos

theorem sum_u : ∑ i, (normalized e).u i = cap e.a := by
  simp only [normalized, ← mul_sum, e.ss, mul_one]

theorem sum_v : ∑ i, (normalized e).v i = cap e.b := by
  simp only [normalized, ← mul_sum, e.st, mul_one]

theorem arithmetic_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  field_simp
  nlinarith [sq_nonneg (x - y)]

theorem width_pos {p : ℕ} (hp : 2 ≤ p) : 0 < width p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  exact div_pos (by positivity) (by linarith)

theorem cap_reciprocal {a : ℝ} (ha : 0 < a) (hl : a < 1) :
    1 / a = 1 + 2 / (cap a - 2) := by
  have hc := cap_gt ha hl
  field_simp
  unfold cap
  field_simp
  ring

theorem large_of_short {m : ℝ} (hm : 3 < m) (hd : Fintype.card I = m + 1)
    (h : 1 / e.a + 1 / e.b < 2 * ((m + 1) / (m - 3))) : Large (normalized e) := by
  rw [Large, sum_u, sum_v, hd]
  have hx := cap_gt e.ha e.a1
  have hy := cap_gt e.hb e.b1
  rw [cap_reciprocal e.ha e.a1, cap_reciprocal e.hb e.b1] at h
  by_contra! hn
  have h1 := arithmetic_bound (sub_pos.mpr hx) (sub_pos.mpr hy)
  have h2 : 4 / (m - 3) ≤ 4 / (cap e.a - 2 + (cap e.b - 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h3 : (m + 1) / (m - 3) = 1 + 4 / (m - 3) := by field_simp; ring
  rw [h3] at h
  simp only [div_eq_mul_inv] at h h1 h2
  linarith

theorem balanced_bound {k l p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ p + 1)
    (hk : 2 < k) (hl : 2 < l) (hs : k + l = p + q + 2) :
    width p + width q ≤ (1 + 2 / ((k : ℝ) - 2)) + (1 + 2 / ((l : ℝ) - 2)) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hk' : 2 < (k : ℝ) := by exact_mod_cast hk
  have hl' : 2 < (l : ℝ) := by exact_mod_cast hl
  have hs' : (k : ℝ) + l = p + (q : ℝ) + 2 := by exact_mod_cast hs
  have hb : 0 ≤ ((k : ℝ) - (p + 1)) * ((k : ℝ) - (q + 1)) := by
    rcases (by omega : k ≤ p + 1 ∨ q + 1 ≤ k) with h1|h1
    · have h2 : (k : ℝ) ≤ p + 1 := by exact_mod_cast h1
      have h3 : (p : ℝ) ≤ q := by exact_mod_cast hpq
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h2 : (q : ℝ) + 1 ≤ k := by exact_mod_cast h1
      have h3 : (p : ℝ) ≤ q := by exact_mod_cast hpq
      exact mul_nonneg (by linarith) (by linarith)
  have hprod : ((k : ℝ) - 2) * (l - 2) ≤ ((p : ℝ) - 1) * (q - 1) := by
    nlinarith [congrArg (fun a => (k : ℝ) * a) hs']
  have ht (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      2 / x + 2 / y = (2 * (x + y)) / (x * y) := by field_simp; ring
  have hw (p : ℕ) (h : 1 < (p : ℝ)) : width p = 1 + 2 / ((p : ℝ) - 1) := by
    unfold width
    field_simp
    ring
  rw [hw p hp', hw q hq']
  have h1 := ht _ _ (sub_pos.mpr hp') (sub_pos.mpr hq')
  have h2 := ht _ _ (sub_pos.mpr hk') (sub_pos.mpr hl')
  rw [show (k : ℝ) - 2 + (l - 2) = (p : ℝ) - 1 + (q - 1) by linarith] at h2
  linarith [div_le_div_of_nonneg_left
    (by linarith : 0 ≤ 2 * ((p : ℝ) - 1 + (q - 1)))
    (mul_pos (sub_pos.mpr hk') (sub_pos.mpr hl')) hprod]

theorem chord {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ p + 1)
    (hd : Fintype.card I = p + q + 1) :
    width p + width q ≤ 1 / e.a + 1 / e.b := by
  obtain ⟨k, l, hs, hk, hl⟩ := integer_capacity (normalized e)
  rw [sum_u] at hk
  rw [sum_v] at hl
  have ha := cap_gt e.ha e.a1
  have hb := cap_gt e.hb e.b1
  have h1 : 2 < k := by exact_mod_cast ha.trans_le hk
  have h2 : 2 < l := by exact_mod_cast hb.trans_le hl
  rw [cap_reciprocal e.ha e.a1, cap_reciprocal e.hb e.b1]
  apply (balanced_bound hp hpq hq h1 h2 (by omega)).trans
  gcongr

theorem average_bound {a b τ u R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 1 + u * a ≤ R * (1 + τ * a)) (hl : 1 - u * b ≤ R * (1 + τ * b)) :
    (1 / a + 1 / b) * (1 - R) ≤ 2 * τ * R := by
  have h1 : (1 / a) * (1 - R) ≤ τ * R - u := by
    rw [one_div, inv_mul_le_iff₀ ha]
    linarith
  have h2 : (1 / b) * (1 - R) ≤ τ * R + u := by
    rw [one_div, inv_mul_le_iff₀ hb]
    linarith
  linarith

/-- The guaranteed retention factor, before using any special realization. -/
theorem retention {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ p + 1)
    (hd : Fintype.card I = p + q + 1) {τ u R : ℝ} (hτ : 0 ≤ τ) (hR : R ≤ 1)
    (hr : 1 + u * e.a ≤ R * (1 + τ * e.a)) (hl : 1 - u * e.b ≤ R * (1 + τ * e.b)) :
    factor p q τ ≤ R := by
  have hd' : 0 < width p + width q + 2 * τ := by
    linarith [width_pos hp, width_pos (hp.trans hpq)]
  rw [factor, div_le_iff₀ hd']
  linarith [mul_le_mul_of_nonneg_right (chord e hp hpq hq hd) (sub_nonneg.mpr hR),
    average_bound e.ha e.hb hr hl]

/-- The slope for the matching construction. -/
def slope (p q : ℕ) (τ : ℝ) : ℝ :=
  τ * (width q - width p) / (width p + width q + 2 * τ)

theorem sharp {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ) :
    |slope p q τ| ≤ τ ∧
    (1 + slope p q τ * (1 / width p)) / (1 + τ * (1 / width p)) = factor p q τ ∧
    (1 - slope p q τ * (1 / width q)) / (1 + τ * (1 / width q)) = factor p q τ := by
  have ha := width_pos hp
  have hb := width_pos hq
  have hd : 0 < width p + width q + 2 * τ := by positivity
  simp only [slope, factor, abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · field_simp
    ring
  · field_simp
    ring

/-- The threshold on the observed retention and bias already forces the
whole exceptional-column description of the sign matrix. -/
theorem rigid_of_budget [Fintype J] (hm : 3 < (Fintype.card J : ℝ))
    (hd : Fintype.card I = Fintype.card J + 1)
    {τ u R : ℝ} (hR : R < 1)
    (hr : 1 + u * e.a ≤ R * (1 + τ * e.a)) (hl : 1 - u * e.b ≤ R * (1 + τ * e.b))
    (hg : τ * R / (1 - R) < (Fintype.card J + 1 : ℝ) / (Fintype.card J - 3)) :
    ∃ (c : I) (f : J ≃ {x // x ≠ c}), e.s c = 1 / cap e.a ∧ e.t c = 1 / cap e.b ∧
      (∀ j, c ∈ e.cut j ↔ e.s (f j) = 0) ∧
      ∀ x, x ≠ c →
        (e.s x = 1 / cap e.a ∧ e.t x = 0 ∧ ∀ j, x ∈ e.cut j ↔ (f j).val = x) ∨
        (e.s x = 0 ∧ e.t x = 1 / cap e.b ∧ ∀ j, x ∉ e.cut j ↔ (f j).val = x) := by
  have hv := average_bound e.ha e.hb hr hl
  have hlt := (div_lt_iff₀ (sub_pos.mpr hR)).mp hg
  have hw : 1 / e.a + 1 / e.b < 2 * ((Fintype.card J + 1 : ℝ) / (Fintype.card J - 3)) :=
    (mul_lt_mul_iff_left₀ (sub_pos.mpr hR)).mp (by linarith)
  have h := large_of_short e hm (by exact_mod_cast hd) hw
  obtain ⟨c, f, h1, h2, h3, h4⟩ := classification _ h hd
  have ha : 0 < cap e.a := by linarith [cap_gt e.ha e.a1]
  have hb : 0 < cap e.b := by linarith [cap_gt e.hb e.b1]
  refine ⟨c, f, ?_⟩
  simpa only [normalized, eq_div_iff ha.ne', eq_div_iff hb.ne', mul_comm (e.s _),
    mul_comm (e.t _), mul_eq_zero, ha.ne', hb.ne', false_or] using And.intro h1
    (And.intro h2 (And.intro h3 h4))

end CHSH.Quantum.Shared.SignSection
