module
public import LeanSmallProblems.BlackHoles.RotationBoostSeed

/-! # A single sublevel test for the non-extreme rotating seed -/
@[expose] public section
noncomputable section
namespace RotationSpinDomain
open RotationBoostSeed

variable {P : Type*} [Fintype P]

def factors (J : P → ℝ) (x : ℝ) := ∏ i, (x ^ 2 + J i ^ 2)

def allowed (J : P → ℝ) (e : ℕ) (B : ℝ) :=
  ∃ x : ℝ, 0 < x ∧ factors J x < B * x ^ e

def threshold (J : P → ℝ) (e : ℕ) :=
  sInf {z : ℝ | ∃ x : ℝ, 0 < x ∧ factors J x / x ^ e = z}

theorem criterion (J : P → ℝ) (e : ℕ) (B : ℝ) :
    allowed J e B ↔ threshold J e < B := by
  unfold threshold
  let S := {z : ℝ | ∃ x : ℝ, 0 < x ∧ factors J x / x ^ e = z}
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  have hn : S.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  rw [csInf_lt_iff hb hn]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨_, ⟨x,hx,rfl⟩, (div_lt_iff₀ (by positivity)).mpr h⟩
  · rintro ⟨_, ⟨x,hx,rfl⟩, h⟩
    exact ⟨x,hx,(div_lt_iff₀ (by positivity)).mp h⟩

theorem lower_spins {J K : P → ℝ} {e : ℕ} {B : ℝ}
    (h : allowed J e B) (hle : ∀ i, |K i| ≤ |J i|) : allowed K e B := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨x,hx,lt_of_le_of_lt (Finset.prod_le_prod₀ (fun i _ => ?_) ?_) h⟩
  · positivity
  · intro i _
    exact add_le_add_right (sq_le_sq.mpr (hle i)) _

theorem rescale (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {L : ℝ} (hL : 0 < L) (x B : ℝ) :
    factors (fun i => L * J i) (L * x) < (B * L ^ a) * (L * x) ^ e ↔
    factors J x < B * x ^ e := by
  have h : factors (fun i => L * J i) (L * x) = L ^ (a + e) * factors J x := by
    simp only [factors, mul_pow, ← mul_add, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ha]
  rw [h, show B * L ^ a * (L * x) ^ e = L ^ (a + e) * (B * x ^ e) by
    rw [mul_pow, pow_add]; ring]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem scale_test (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {L : ℝ} (hL : 0 < L) (B : ℝ) :
    allowed (fun i => L * J i) e (B * L ^ a) ↔ allowed J e B := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x/L, by positivity, (rescale J ha hL _ B).mp ?_⟩
    rwa [mul_div_cancel₀ _ hL.ne']
  · rintro ⟨x,hx,h⟩
    exact ⟨L*x, by positivity, (rescale J ha hL _ B).mpr h⟩

theorem normalized (J : P → ℝ) {e a : ℕ} (ha : a + e = 2 * Fintype.card P)
    {L : ℝ} (hL : 0 < L) (m : ℝ) :
    (∃ r : ℝ, 0 < r ∧ delta (fun i => J i / L) m e r < 0) ↔
    threshold J e < m * L ^ a := by
  have ht := scale_test (fun i => J i / L) ha hL m
  simp only [mul_div_cancel₀ _ hL.ne'] at ht
  rw [← criterion, ht]
  simp only [allowed, factors, delta, sub_neg]

theorem outer_root {A : P → ℝ} {e : ℕ} (he : e < 2 * Fintype.card P)
    {m r : ℝ} (hr : 0 < r) (h : delta A m e r < 0) :
    ∃ R : ℝ, r < R ∧ delta A m e R = 0 := by
  let b := max 1 (max m r) + 1
  have hb : max 1 (max m r) < b := by unfold b; linarith
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hb
  obtain ⟨hm,hs⟩ := max_lt_iff.mp h2
  have hbig : 0 < delta A m e b := by
    have hl : 0 < delta A (max 1 (max m r) + 1/2) e b :=
      outside _ (by linarith [le_max_left (1 : ℝ) (max m r)])
        (by unfold b; linarith) he
    have hh := mul_le_mul_of_nonneg_right
      (show m ≤ max 1 (max m r) + 1/2 by
        linarith [(le_max_left m r).trans (le_max_right 1 (max m r))])
      (pow_nonneg (hr.trans hs).le e)
    unfold delta at *
    linarith
  have hc : Continuous (delta A m e) := by unfold delta; fun_prop
  obtain ⟨R,hR,hz⟩ := intermediate_value_Icc hs.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h.le,hbig.le⟩)
  exact ⟨R,lt_of_le_of_ne hR.1 (by rintro rfl; linarith), hz⟩

end RotationSpinDomain
