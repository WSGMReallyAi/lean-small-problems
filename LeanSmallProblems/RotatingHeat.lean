module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
# Heat response for rotating black holes at fixed angular momentum and charges

Use x = S/π, b = Q², c = Q⁴ + 4J² (Kerr–Newman) or c = 4J² (Kerr–Sen).
For the pairwise-equal STU family see stuB and stuC.
We take the mass formula as input. At fixed b,c, the first law gives
4πT = 2 dM/dx. Thus t = 4π√x T and w = 4π² x^(3/2) (U + 3T/(2S)),
where U = (∂T/∂S) at fixed J,Q. The static upper bound in arXiv:2610.35264
(7) would read w ≤ 1. See also arXiv:2507.17812 §3.
-/

@[expose] public section
noncomputable section
namespace RotatingHeat

def twiceMass (b c x : ℝ) := √(x + 2 * b + c / x)
def temp (b c x : ℝ) := (1 - c / x ^ 2) / twiceMass b c x
def t (b c x : ℝ) := √x * temp b c x
def w (b c x : ℝ) := x * √x * deriv (temp b c) x + 3 * t b c x / 2
def ratio (b c x : ℝ) := twiceMass b c x / √x

variable {b c x : ℝ}

theorem mass_deriv (hx : 0 < x) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasDerivAt (twiceMass b c) (temp b c x / 2) x := by
  have hd := hasDerivAt_id' x
  have h := ((hd.add_const (2 * b)).add ((hasDerivAt_const x c).div hd hx.ne')).sqrt
    (show x + 2 * b + c / x ≠ 0 by positivity)
  convert h using 1
  · rfl
  simp [temp, twiceMass]
  ring

theorem temp_deriv (hx : 0 < x) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    HasDerivAt (temp b c)
      ((2 * c / x ^ 3 - temp b c x ^ 2 / 2) / twiceMass b c x) x := by
  have hm : 0 < twiceMass b c x := by unfold twiceMass; positivity
  have hn : HasDerivAt (fun y : ℝ => 1 - c / y ^ 2) (2 * c / x ^ 3) x := by
    convert (((hasDerivAt_const x c).div ((hasDerivAt_id' x).pow 2)
      (by simp [hx.ne'])).const_sub 1) using 1
    simp
    field_simp
  convert hn.div (mass_deriv hx hb hc) hm.ne' using 1
  · rfl
  unfold temp
  field_simp

/-- The equations remaining after eliminating the entropy scale. -/
structure State (q d r z y : ℝ) : Prop where
  charge : 0 ≤ q
  coeff : 0 ≤ d
  outer : d ≤ 1
  pos : 0 < r
  mass : r ^ 2 = 1 + 2 * q + d
  heat : z * r = 1 - d
  response : (2 * y + z) * r = 4 - z ^ 2

theorem reduce (hx : 0 < x) (hb : 0 ≤ b) (hc : 0 ≤ c) (ho : c ≤ x ^ 2) :
    State (b / x) (c / x ^ 2) (ratio b c x) (t b c x) (w b c x) := by
  have hm : 0 < twiceMass b c x := by unfold twiceMass; positivity
  have hs := Real.sqrt_pos.mpr hx
  refine ⟨by positivity, by positivity, (div_le_one (by positivity)).mpr ho,
    div_pos hm hs, ?_, ?_, ?_⟩
  · unfold ratio twiceMass
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx.le]
    field_simp
  · unfold t temp ratio
    field_simp
  · unfold w t ratio
    rw [(temp_deriv hx hb hc).deriv]
    rw [mul_pow, Real.sq_sqrt hx.le]
    unfold temp
    field_simp
    ring

variable {q d r z y : ℝ}

def k (z : ℝ) := (√(z ^ 2 + 8) - z) / 2
def cap (z : ℝ) := ((4 - z ^ 2) / k z - z) / 2

theorem k_props (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 ≤ k z ∧ (k z) ^ 2 + z * k z = 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ z ^ 2 + 8 by positivity)
  have hp := Real.sqrt_nonneg (z ^ 2 + 8)
  unfold k
  constructor
  · nlinarith
  · nlinarith

theorem State.domain (h : State q d r z y) : 0 ≤ z ∧ z ≤ 1 := by
  have hr : 1 ≤ r := by nlinarith [h.mass, h.pos, h.coeff, h.charge]
  constructor
  · exact nonneg_of_mul_nonneg_left (by linarith [h.heat, h.outer] : 0 ≤ z * r) h.pos
  · apply le_of_mul_le_mul_right _ h.pos
    linarith [h.heat, h.coeff]

/-- Exact signed deviation from the proposed static threshold. -/
theorem State.gap (h : State q d r z y) :
    r ^ 2 * (r + 1 + q) * (y - 1) = (2 + z) * (d - q ^ 2) := by
  have he : 2 * r ^ 2 * (y - 1) = (2 + z) * (r - 1 - q) * 2 := by
    linear_combination r * h.response - (2 + z) * (h.heat + h.mass)
  linear_combination (r + 1 + q) / 2 * he + (2 + z) * h.mass

theorem State.sign (h : State q d r z y) :
    (1 ≤ y ↔ q ^ 2 ≤ d) ∧ (1 = y ↔ q ^ 2 = d) ∧ (1 < y ↔ q ^ 2 < d) := by
  have ha : 0 < r ^ 2 * (r + 1 + q) := by
    have := h.pos
    have := h.charge
    positivity
  have hb : 0 < 2 + z := by linarith [h.domain.1]
  rw [← sub_nonneg (b := (1:ℝ)), ← sub_nonneg (b := q ^ 2),
    ← sub_pos (b := (1:ℝ)), ← sub_pos (b := q ^ 2)]
  have he := h.gap
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_nonneg_iff_of_pos_left ha, he, mul_nonneg_iff_of_pos_left hb]
  · constructor
    · intro e
      apply (mul_left_cancel₀ hb.ne')
      linear_combination he + (r ^ 2 * (r + 1 + q)) * e
    · intro e
      apply (mul_left_cancel₀ ha.ne')
      linear_combination -he + (2 + z) * e
  · rw [← mul_pos_iff_of_pos_left ha, he, mul_pos_iff_of_pos_left hb]

theorem State.upper (h : State q d r z y) : y ≤ cap z ∧ (y = cap z ↔ q = 0) := by
  obtain ⟨hz, hz'⟩ := h.domain
  obtain ⟨hk, he⟩ := k_props hz hz'
  have hk' : 0 < k z := by linarith
  have hr := h.pos
  have hp : 0 < 2 * y + z := pos_of_mul_pos_left
    (by nlinarith [h.response] : 0 < (2 * y + z) * r) hr.le
  have heq : (r - k z) * (r + k z + z) = 2 * q := by
    linear_combination h.mass + h.heat - he
  have hs : 0 < r + k z + z := by positivity
  have hl : k z ≤ r := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (heq.symm ▸ mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.charge) hs)
  have hcap : (2 * cap z + z) * k z = 4 - z ^ 2 := by
    unfold cap
    field_simp
    ring
  constructor
  · apply le_of_mul_le_mul_right _ hk'
    nlinarith [h.response, mul_le_mul_of_nonneg_left hl hp.le]
  · constructor
    · intro e
      rw [← e, ← h.response] at hcap
      have := mul_left_cancel₀ hp.ne' hcap
      rw [this] at heq
      linarith
    · intro e
      rw [e, mul_zero] at heq
      have := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hs.ne')
      have hh := h.response
      rw [this] at hh
      apply le_antisymm <;> apply le_of_mul_le_mul_right _ hk' <;> linarith

theorem State.lower (h : State q d r z y) :
    0 < y ∧ 3 * z - z ^ 3 ≤ 2 * y ∧ (3 * z - z ^ 3 = 2 * y ↔ d = 0) := by
  obtain ⟨hz, hz'⟩ := h.domain
  have hp : 0 < 2 * y + z := pos_of_mul_pos_left
    (by nlinarith [h.response] : 0 < (2 * y + z) * r) h.pos.le
  have he : 2 * y - (3 * z - z ^ 3) = (2 * y + z) * d := by
    linear_combination z * h.response - (2 * y + z) * h.heat
  have hl := sub_nonneg.mp (he.symm ▸ mul_nonneg hp.le h.coeff :
    0 ≤ 2 * y - (3 * z - z ^ 3))
  refine ⟨?_, hl, ?_⟩
  · nlinarith [mul_nonneg hz (show 0 ≤ 2 - z ^ 2 by nlinarith)]
  · rw [eq_comm, ← sub_eq_zero, he, mul_eq_zero, or_iff_right hp.ne']

/-- Inverse map from a point between the two envelopes. -/
theorem realize (hz : 0 ≤ z) (hz' : z ≤ 1) (hy : 0 < y)
    (hl : 3 * z - z ^ 3 ≤ 2 * y) (hu : y ≤ cap z) : ∃ q d r, State q d r z y := by
  let R := (4 - z ^ 2) / (2 * y + z)
  have hp : 0 < 2 * y + z := by positivity
  have hr : 0 < R := div_pos (by nlinarith) hp
  have he : (2 * y + z) * R = 4 - z ^ 2 := mul_div_cancel₀ _ hp.ne'
  obtain ⟨hk, hk2⟩ := k_props hz hz'
  have hk' : 0 < k z := by linarith
  have hrk : k z ≤ R := by
    unfold cap at hu
    have hle : 2 * y + z ≤ (4 - z ^ 2) / k z := by linarith
    apply le_of_mul_le_mul_left _ hp
    rw [he]
    exact (le_div_iff₀ hk').mp hle
  refine ⟨(R ^ 2 + z * R - 2) / 2, 1 - z * R, R, ?_, ?_, ?_, hr, by ring, by ring, he⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hrk) (show 0 ≤ R + k z + z by positivity)]
  · apply nonneg_of_mul_nonneg_left _ hp
    linarith only [hl, congrArg (fun v => z * v) he]
  · exact sub_le_self 1 (by positivity)

/-- Realization with entropy π. The overall scale cancels in t and w. -/
theorem State.unit (h : State q d r z y) : t q d 1 = z ∧ w q d 1 = y := by
  have H := reduce (by norm_num : (0:ℝ) < 1) h.charge h.coeff (by simpa using h.outer)
  simp only [one_pow, div_one] at H
  have hr : ratio q d 1 = r := by nlinarith [H.mass, h.mass, H.pos, h.pos]
  have ht := H.heat
  have hw := H.response
  rw [hr] at ht hw
  have e := mul_right_cancel₀ h.pos.ne' (ht.trans h.heat.symm)
  rw [e] at hw
  exact ⟨e, by linarith [mul_right_cancel₀ h.pos.ne' (hw.trans h.response.symm)]⟩

def newman (Q J : ℝ) := Q ^ 4 + 4 * J ^ 2
def sen (_Q J : ℝ) := 4 * J ^ 2

def Attains (C : ℝ → ℝ → ℝ) (z y : ℝ) : Prop :=
  ∃ Q J x : ℝ, 0 < x ∧ C Q J ≤ x ^ 2 ∧ t (Q ^ 2) (C Q J) x = z ∧ w (Q ^ 2) (C Q J) x = y

variable {Q J : ℝ}

theorem newman_test (hx : 0 < x) (ho : newman Q J ≤ x ^ 2) :
    1 ≤ w (Q ^ 2) (newman Q J) x ∧
    (1 = w (Q ^ 2) (newman Q J) x ↔ J = 0) ∧
    (w (Q ^ 2) (newman Q J) x = cap (t (Q ^ 2) (newman Q J) x) ↔ Q = 0) := by
  have h := reduce hx (sq_nonneg Q) (by unfold newman; positivity) ho
  rw [h.sign.1, h.sign.2.1, h.upper.2, div_pow, ← pow_mul,
    div_le_div_iff_of_pos_right (by positivity), div_left_inj₀ (by positivity)]
  unfold newman
  norm_num [div_eq_zero_iff, hx.ne']
  nlinarith [sq_nonneg J]

theorem sen_test (hx : 0 < x) (ho : sen Q J ≤ x ^ 2) :
    (1 ≤ w (Q ^ 2) (sen Q J) x ↔ Q ^ 4 ≤ 4 * J ^ 2) ∧
    (1 = w (Q ^ 2) (sen Q J) x ↔ Q ^ 4 = 4 * J ^ 2) ∧
    (w (Q ^ 2) (sen Q J) x = cap (t (Q ^ 2) (sen Q J) x) ↔ Q = 0) := by
  have h := reduce hx (sq_nonneg Q) (by unfold sen; positivity) ho
  rw [h.sign.1, h.sign.2.1, h.upper.2, div_pow, ← pow_mul,
    div_le_div_iff_of_pos_right (by positivity), div_left_inj₀ (by positivity)]
  norm_num [sen, div_eq_zero_iff, hx.ne']

/-- At each normalized temperature the RN and Kerr curves delimit the whole region. -/
theorem newman_region : Attains newman z y ↔ 0 ≤ z ∧ z ≤ 1 ∧ 1 ≤ y ∧ y ≤ cap z := by
  constructor
  · rintro ⟨Q, J, x, hx, ho, rfl, rfl⟩
    have h := reduce hx (sq_nonneg Q) (by unfold newman; positivity) ho
    exact ⟨h.domain.1, h.domain.2, (newman_test hx ho).1, h.upper.1⟩
  · rintro ⟨hz, hz', hy, hu⟩
    have hl : 3 * z - z ^ 3 ≤ 2 * y := by
      nlinarith [mul_nonneg (sq_nonneg (z - 1)) (show 0 ≤ z + 2 by positivity)]
    obtain ⟨q, d, r, h⟩ := realize hz hz' (by linarith) hl hu
    have hc : newman (√q) (√(d - q ^ 2) / 2) = d := by
      unfold newman
      rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt h.charge, div_pow,
        Real.sq_sqrt (sub_nonneg.mpr (h.sign.1.mp hy))]
      ring
    refine ⟨√q, √(d - q ^ 2) / 2, 1, one_pos, ?_⟩
    rw [hc, Real.sq_sqrt h.charge, one_pow]
    exact ⟨h.outer, h.unit⟩

/-- For Kerr–Sen the lower endpoint at zero temperature is excluded. -/
theorem sen_region : Attains sen z y ↔
    0 ≤ z ∧ z ≤ 1 ∧ 0 < y ∧ 3 * z - z ^ 3 ≤ 2 * y ∧ y ≤ cap z := by
  constructor
  · rintro ⟨Q, J, x, hx, ho, rfl, rfl⟩
    have h := reduce hx (sq_nonneg Q) (by unfold sen; positivity) ho
    exact ⟨h.domain.1, h.domain.2, h.lower.1, h.lower.2.1, h.upper.1⟩
  · rintro ⟨hz, hz', hy, hl, hu⟩
    obtain ⟨q, d, r, h⟩ := realize hz hz' hy hl hu
    have hc : sen (√q) (√d / 2) = d := by
      unfold sen
      rw [div_pow, Real.sq_sqrt h.coeff]
      ring
    refine ⟨√q, √d / 2, 1, one_pos, ?_⟩
    rw [hc, Real.sq_sqrt h.charge, one_pow]
    exact ⟨h.outer, h.unit⟩

theorem kerr_state (hz : 0 ≤ z) (hz' : z ≤ 1) :
    State 0 ((k z) ^ 2 - 1) (k z) z (cap z) := by
  obtain ⟨hk, he⟩ := k_props hz hz'
  have hk' : 0 < k z := by linarith
  refine ⟨le_rfl, by nlinarith, by nlinarith, hk', by ring, by linarith, ?_⟩
  unfold cap
  field_simp
  ring

theorem cap_ge_one (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1 ≤ cap z ∧ (1 = cap z ↔ z = 1) := by
  obtain ⟨hk, he⟩ := k_props hz hz'
  have H := kerr_state hz hz'
  rw [H.sign.1, H.sign.2.1]
  refine ⟨by nlinarith, fun e => ?_, fun e => ?_⟩
  · have : k z = 1 := by nlinarith
    rw [this] at he
    linarith
  · subst z
    nlinarith

theorem kerr_example :
    newman 0 (3 / 8) < 1 ^ 2 ∧ t 0 (newman 0 (3 / 8)) 1 = 7 / 20 ∧
    w 0 (newman 0 (3 / 8)) 1 = 172 / 125 := by
  have h : State 0 (newman 0 (3 / 8)) (5 / 4) (7 / 20) (172 / 125) := by
    constructor <;> norm_num [newman]
  exact ⟨by norm_num [newman], h.unit⟩

/-- Recover the outer branch from the mass equation and conversely. -/
theorem outer_branch {M : ℝ} (hx : 0 < x) (hm : 0 < M) :
    (twiceMass b c x = 2 * M ∧ c ≤ x ^ 2) ↔
    (0 ≤ (2 * M ^ 2 - b) ^ 2 - c ∧ x = 2 * M ^ 2 - b + √((2 * M ^ 2 - b) ^ 2 - c)) := by
  let a := 2 * M ^ 2 - b
  have aux : twiceMass b c x = 2 * M ↔ x ^ 2 - 2 * a * x + c = 0 := by
    unfold twiceMass a
    constructor
    · intro e
      have hh : 0 ≤ x + 2 * b + c / x := (Real.sqrt_pos.mp (e.symm ▸
        (by positivity : 0 < 2 * M))).le
      rw [Real.sqrt_eq_iff_eq_sq hh (by positivity)] at e
      field_simp at e
      linarith
    · intro e
      have hh : x + 2 * b + c / x = (2 * M) ^ 2 := by field_simp; linarith
      rw [hh, Real.sqrt_sq (by positivity)]
  rw [aux]
  change _ ↔ 0 ≤ a ^ 2 - c ∧ x = a + √(a ^ 2 - c)
  constructor
  · rintro ⟨he, ho⟩
    have hxa : 0 ≤ x - a := nonneg_of_mul_nonneg_left (by nlinarith : 0 ≤ (x - a) * x) hx
    rw [show a ^ 2 - c = (x - a) ^ 2 by linarith, Real.sqrt_sq hxa]
    exact ⟨sq_nonneg _, by ring⟩
  · rintro ⟨hd, he⟩
    have hh : (x - a) ^ 2 = a ^ 2 - c := by rw [he, add_sub_cancel_left, Real.sq_sqrt hd]
    have hxa : 0 ≤ x - a := by linarith [Real.sqrt_nonneg (a ^ 2 - c)]
    constructor <;> nlinarith [mul_nonneg hx.le hxa]

/-- Normalized departure from the static Penrose-type inequality, (4) in
arXiv:2610.35264. Its left minus right side is √x (r + z - 2) / 2. -/
theorem State.bridge (h : State q d r z y) :
    2 * r * (y - 1) = -(2 + z) * (r + z - 2) := by
  linear_combination h.response

/-- Spin correction at fixed z. Here s denotes 4 J²/x². -/
theorem State.correction {s : ℝ} (h : State q d r z y)
    (hs : 0 ≤ s) (hd : d - q ^ 2 ≤ s) :
    (k z) ^ 2 * (k z + 1) * (y - 1) ≤ (2 + z) * s ∧
    2 ≤ r + z + s / r := by
  have hq := h.charge
  have hr := h.pos
  obtain ⟨hz, hz'⟩ := h.domain
  obtain ⟨hk, he⟩ := k_props hz hz'
  have hk' : 0 < k z := by linarith
  have hl : k z ≤ r := by
    apply le_of_mul_le_mul_right _ (show 0 < r + k z + z by positivity)
    nlinarith [h.mass, h.heat]
  have hm : r ^ 2 * (r + 1 + q) * (y - 1) ≤ (2 + z) * s := by
    rw [h.gap]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  constructor
  · rcases le_total y 1 with h1 | h1
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1)).trans
        (by positivity)
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h1)) hm
      exact mul_le_mul (by gcongr) (by linarith) (by positivity) (by positivity)
  · have heq : (r + 1 + q) * (r - 1 - q) = d - q ^ 2 := by
      linear_combination h.mass
    have hle : 2 * (r - 1 - q) ≤ s := by
      rcases le_total r (1 + q) with ha | ha
      · linarith
      · nlinarith [mul_nonneg (show 0 ≤ r + 1 + q - 2 by linarith)
          (show 0 ≤ r - 1 - q by linarith)]
    rw [← sub_le_iff_le_add', le_div_iff₀ hr]
    nlinarith [h.mass, h.heat]

/-- Cvetič et al., arXiv:1806.11134 (3.85), in their charge normalization. -/
def stuB (P R : ℝ) := 8 * (P ^ 2 + R ^ 2)
def stuC (P R J : ℝ) := 256 * P ^ 2 * R ^ 2 + 4 * J ^ 2

theorem stu_mass (P R J : ℝ) (hx : 0 < x) :
    (twiceMass (stuB P R) (stuC P R J) x / 2) ^ 2 =
      ((x + 16 * P ^ 2) * (x + 16 * R ^ 2) + 4 * J ^ 2) / (4 * x) := by
  unfold twiceMass stuB stuC
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem stu_test {P R : ℝ} (hx : 0 < x) (ho : stuC P R J ≤ x ^ 2) :
    let b := stuB P R
    let c := stuC P R J
    let z := t b c x
    let y := w b c x
    let r := ratio b c x
    let s := 4 * J ^ 2 / x ^ 2
    (1 ≤ y ↔ 64 * (P ^ 2 - R ^ 2) ^ 2 ≤ 4 * J ^ 2) ∧
    (1 = y ↔ 64 * (P ^ 2 - R ^ 2) ^ 2 = 4 * J ^ 2) ∧
    (k z) ^ 2 * (k z + 1) * (y - 1) ≤ (2 + z) * s ∧ 2 ≤ r + z + s / r := by
  have h := reduce hx (show 0 ≤ stuB P R by unfold stuB; positivity)
    (by unfold stuC; positivity) ho
  dsimp only
  rw [h.sign.1, h.sign.2.1, div_pow, div_le_div_iff_of_pos_right (by positivity),
    div_left_inj₀ (by positivity)]
  refine ⟨?_, ?_, h.correction (by positivity) ?_⟩
  · unfold stuB stuC
    constructor <;> intro <;> linarith
  · unfold stuB stuC
    constructor <;> intro <;> linarith
  · rw [div_pow, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
    unfold stuB stuC
    nlinarith [sq_nonneg (P ^ 2 - R ^ 2)]

/-- At every z below 1 a nonzero Kerr spin attains both the upper envelope
and equality in the spin correction. This fixes the coefficient pointwise. -/
theorem kerr_sharp (hz : 0 ≤ z) (hz' : z < 1) :
    ∃ J : ℝ, 0 < 4 * J ^ 2 ∧ 4 * J ^ 2 ≤ 1 ∧ t 0 (4 * J ^ 2) 1 = z ∧
      w 0 (4 * J ^ 2) 1 = cap z ∧
      (k z) ^ 2 * (k z + 1) * (cap z - 1) = (2 + z) * (4 * J ^ 2) := by
  obtain ⟨hk, he⟩ := k_props hz hz'.le
  have hk' : 0 < k z := by linarith
  have hd : 0 < (k z) ^ 2 - 1 := by nlinarith [mul_lt_mul_of_pos_right hz' hk']
  have H := kerr_state hz hz'.le
  refine ⟨√((k z) ^ 2 - 1) / 2, ?_⟩
  rw [show 4 * (√((k z) ^ 2 - 1) / 2) ^ 2 = (k z) ^ 2 - 1 by
    rw [div_pow, Real.sq_sqrt hd.le]
    ring]
  exact ⟨hd, H.outer, H.unit.1, H.unit.2, by simpa using H.gap⟩

end RotatingHeat
