module
public import LeanSmallProblems.BlackHoles.RotationFreeSpin

/-! # Fixed physical mass for the rotating Kaluza–Klein family -/
@[expose] public section
noncomputable section
namespace RotationFixedBoost
open Real RotationBoostSeed RotationSpinDomain

def poly (M c b : ℝ) := b * (M + (1 - c) * b)

theorem increasing {M c : ℝ} (hM : 0 < M) (hc : c ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) : poly M c x < poly M c y := by
  have : 0 < (y - x) * (M + (1 - c) * (x + y)) := by
    have hy : 0 < y := by linarith
    have : 0 ≤ 1 - c := by linarith
    have : 0 < y - x := by linarith
    positivity
  unfold poly
  linarith

theorem unique {M c : ℝ} (hM : 0 < M) (hc : c ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : poly M c x = poly M c y) : x = y := by
  rcases lt_trichotomy x y with l|r|g
  · exact ((increasing hM hc hx l).ne h).elim
  · exact r
  · exact ((increasing hM hc hy g).ne h.symm).elim

theorem charge_range {M q c : ℝ} (hM : 0 < M) (hq : 0 ≤ q)
    (hc : 0 < c) (hu : c ≤ 1) :
    (∃ b : ℝ, 0 ≤ b ∧ 0 < M - c * b ∧ poly M c b = 4 * q ^ 2) ↔ 2 * c * q < M := by
  have he : poly M c (M / c) = (M / c) ^ 2 := by
    unfold poly
    field_simp
    ring
  have hiff : 4 * q ^ 2 < poly M c (M / c) ↔ 2 * c * q < M := by
    rw [he, show 4 * q ^ 2 = (2 * q)^2 by ring, sq_lt_sq, abs_of_nonneg (by positivity : 0 ≤ 2 * q),
      abs_of_pos (by positivity : 0 < M / c), div_eq_mul_inv]
    rw [← div_eq_mul_inv, lt_div_iff₀ hc]
    ring_nf
  constructor
  · rintro ⟨b,hb,hm,h⟩
    rw [← hiff, ← h]
    exact increasing hM hu hb ((lt_div_iff₀ hc).mpr (by linarith))
  · intro h
    have hl : poly M c 0 ≤ 4 * q ^ 2 := by rw [poly, zero_mul]; positivity
    have hh := hiff.mpr h
    have hcont : Continuous (poly M c) := by unfold poly; fun_prop
    obtain ⟨b,hb,heq⟩ := intermediate_value_Icc (by positivity : 0 ≤ M / c)
      hcont.continuousOn (show 4 * q ^ 2 ∈ Set.Icc _ _ from ⟨hl,hh.le⟩)
    have hb' : b < M / c := lt_of_le_of_ne hb.2 (by rintro rfl; linarith)
    refine ⟨b,hb.1,?_,heq⟩
    linarith [(lt_div_iff₀ hc).mp hb']

theorem reconstruct {m b q : ℝ} (hm : 0 < m) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (he : b * (m + b) = 4 * q ^ 2) :
    ∃ u : ℝ, m * sinh u ^ 2 = b ∧ m * sinh u * cosh u / 2 = q := by
  let u := arsinh (√(b / m))
  have hs : sinh u = √(b / m) := sinh_arsinh _
  have hx : m * sinh u ^ 2 = b := by
    rw [hs, sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']
  have hy : m * cosh u ^ 2 = m + b := by
    rw [show cosh u ^ 2 = 1 + sinh u ^ 2 by linarith [cosh_sq_sub_sinh_sq u]]
    linarith
  have hh : 0 ≤ sinh u := hs.symm ▸ sqrt_nonneg _
  have hp := cosh_pos u
  refine ⟨u,hx,?_⟩
  have h : (m * sinh u * cosh u / 2) ^ 2 = q ^ 2 := by
    rw [show (m * sinh u * cosh u / 2) ^ 2 =
        (m * sinh u ^ 2) * (m * cosh u ^ 2) / 4 by ring, hx, hy, he]
    ring
  have h' := congrArg Real.sqrt h
  rwa [sqrt_sq (by positivity : 0 ≤ m * sinh u * cosh u / 2), sqrt_sq hq] at h'

variable {P : Type*} [Fintype P]

def seed (J : P → ℝ) (e : ℕ) (M q c : ℝ) :=
  ∃ m u : ℝ, 0 < m ∧ M = m + c * (m * sinh u ^ 2) ∧ m * sinh u * cosh u / 2 = q ∧
    ∃ r : ℝ, 0 < r ∧ delta (fun i => J i / (m * cosh u)) m e r < 0

def budget (M c b : ℝ) (a : ℕ) :=
  (M - c * b) * (√((M - c * b) * (M - c * b + b))) ^ a

theorem length_eq {m u : ℝ} (hm : 0 < m) :
    m * cosh u = √(m * (m + m * sinh u ^ 2)) := by
  have h : m * (m + m * sinh u ^ 2) = (m * cosh u) ^ 2 := by
    rw [mul_pow, show cosh u ^ 2 = 1 + sinh u ^ 2 by linarith [cosh_sq_sub_sinh_sq u]]
    ring
  rw [h, sqrt_sq (mul_pos hm (cosh_pos _)).le]

theorem joint (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {M q c : ℝ} (hq : 0 ≤ q) :
    seed J e M q c ↔ ∃ b : ℝ, 0 ≤ b ∧ 0 < M - c * b ∧ poly M c b = 4 * q ^ 2 ∧
      threshold J e < budget M c b a := by
  constructor
  · rintro ⟨m,u,hm,hM,hu,h⟩
    let b := m * sinh u ^ 2
    have hx : M - c * b = m := by unfold b; linarith
    refine ⟨b, by unfold b; positivity, hx.symm ▸ hm, ?_, ?_⟩
    · rw [poly, show M + (1 - c) * b = m + b by linarith, ← hu]
      unfold b
      rw [div_pow, mul_pow (_ * _) (cosh u), show cosh u ^ 2 = 1 + sinh u ^ 2 by
        linarith [cosh_sq_sub_sinh_sq u]]
      ring
    · have hh := (normalized J ha (mul_pos hm (cosh_pos u)) m).mp h
      rwa [budget, hx, show √(m * (m + b)) = m * cosh u from (length_eq hm).symm]
  · rintro ⟨b,hb,hm,hq',h⟩
    have hpoly : b * (M - c * b + b) = 4 * q ^ 2 := by unfold poly at hq'; linarith
    obtain ⟨u,hu,he⟩ := reconstruct hm hb hq hpoly
    refine ⟨_,u,hm,by rw [hu]; ring,he,(normalized J ha (mul_pos hm (cosh_pos u)) _).mpr ?_⟩
    rw [length_eq hm, hu]
    exact h


theorem for_charge (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {M q c b : ℝ} (hM : 0 < M) (hq : 0 ≤ q) (hu : c ≤ 1)
    (hb : 0 ≤ b) (hm : 0 < M - c * b) (he : poly M c b = 4 * q ^ 2) :
    seed J e M q c ↔ allowed J e (budget M c b a) := by
  rw [joint J ha hq, criterion]
  constructor
  · rintro ⟨d,hd,_,hp,h⟩
    rwa [← unique hM hu hd hb (hp.trans he.symm)]
  · exact fun h => ⟨b,hb,hm,he,h⟩

/-- Exact condition for every spin vector vanishing on Z, at fixed mass and charge. -/
theorem arbitrary (Z : Finset P) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    (hp : 0 < a) {M q c : ℝ} (hM : 0 < M) (hq : 0 ≤ q) (hc : 0 < c) (hu : c ≤ 1) :
    (∀ J : P → ℝ, (∀ i ∈ Z, J i = 0) → seed J e M q c) ↔
    2 * c * q < M ∧ e < 2 * Z.card := by
  by_cases h : 2 * c * q < M
  · obtain ⟨b,hb,hm,he⟩ := (charge_range hM hq hc hu).mpr h
    have hB : 0 < budget M c b a := by unfold budget; positivity
    simp_rw [for_charge _ ha hM hq hu hb hm he, and_iff_right h]
    exact RotationFreeSpin.independent Z ha hp hB
  · refine iff_of_false (fun hall => ?_) (fun hh => h hh.1)
    obtain ⟨b,hb,hm,he,_⟩ := (joint _ ha hq).mp (hall 0 (by simp))
    exact h ((charge_range hM hq hc hu).mp ⟨b,hb,hm,he⟩)

/-- A single corner decides a whole symmetric box, with no sign enumeration. -/
theorem box (J : P → ℝ) {e : ℕ} {M q c : ℝ} :
    (∀ K : P → ℝ, (∀ i, |K i| ≤ |J i|) → seed K e M q c) ↔ seed J e M q c := by
  constructor
  · exact fun h => h J (fun _ => le_rfl)
  · rintro ⟨m,u,hm,hM,hu,h⟩ K hK
    refine ⟨m,u,hm,hM,hu,?_⟩
    simp only [delta, sub_neg] at h ⊢
    apply lower_spins (J := fun i => J i / (m * cosh u)) (e := e) (B := m) h
    intro i
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right (hK i) (abs_nonneg _)

theorem budget_mono {M c x y : ℝ} (hc : 1 / 2 ≤ c) (hu : c ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < M - c * y) (a : ℕ) :
    budget M c y a ≤ budget M c x a := by
  have hcp : 0 ≤ c := by linarith
  have hyp := hx.trans hxy
  have hM : 0 ≤ M := by linarith [mul_nonneg hcp hyp]
  have hm : M - c * y ≤ M - c * x := by nlinarith
  have hd : 0 ≤ (y - x) * ((2 * c - 1) * M + c * (1 - c) * (x + y)) := by
    have : 0 ≤ y - x := by linarith
    have : 0 ≤ 2 * c - 1 := by linarith
    have : 0 ≤ 1 - c := by linarith
    positivity
  apply mul_le_mul hm _ (by positivity) (hy.le.trans hm)
  apply pow_le_pow_left₀ (sqrt_nonneg _) _ a
  apply sqrt_le_sqrt
  linarith

/-- Test one corner for a range of total charges and independent bounded spins. -/
theorem full_box (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {M q c : ℝ} (hM : 0 < M) (hq : 0 ≤ q) (hc : 1 / 2 ≤ c) (hu : c ≤ 1) :
    (∀ q' : ℝ, 0 ≤ q' → q' ≤ q → ∀ K : P → ℝ, (∀ i, |K i| ≤ |J i|) →
      seed K e M q' c) ↔ seed J e M q c := by
  constructor
  · exact fun h => h q hq le_rfl J (fun _ => le_rfl)
  intro h q' hl hh
  apply (box J).mpr
  obtain ⟨y,hy,hmy,hey,hJ⟩ := (joint J ha hq).mp h
  have hp : 0 < c := by linarith
  have ht := (charge_range hM hq hp hu).mp ⟨y,hy,hmy,hey⟩
  obtain ⟨x,hx,hmx,hex⟩ := (charge_range hM hl hp hu).mpr (by nlinarith)
  have hxy : x ≤ y := by
    by_contra! hlt
    nlinarith [increasing hM hu hy hlt]
  exact (joint J ha hl).mpr ⟨x,hx,hmx,hex,hJ.trans_le (budget_mono hc hu hx hxy hmy a)⟩

end RotationFixedBoost
