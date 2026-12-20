module
public import LeanSmallProblems.BlackHoles.RotationRodDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # A scale improvement from small normalized energy and a linear blow-up hypothesis -/
@[expose] public section
noncomputable section
namespace RotationAxisDecay
open Filter Set Topology MeasureTheory

theorem quotient {E : ℝ → ℝ} {r D : ℝ} (hr : 0 < r)
    (hd : HasDerivAt E D r) (hf : 2 * E r ≤ r * D) :
    0 ≤ deriv (fun x => E x / x ^ 2) r := by
  have h := hd.div ((hasDerivAt_id' r).pow 2) (by positivity : r ^ 2 ≠ 0)
  change 0 ≤ deriv (E / ((fun x => x) ^ 2)) r
  rw [h.deriv]
  norm_num [Pi.pow_apply]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hf hr.le]

theorem linear {E : ℝ → ℝ} {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hc : AbsolutelyContinuousOnInterval (fun x => E x / x ^ 2) r R)
    (hd : ∀ᵐ x ∂volume.restrict (Icc r R),
      ∃ D, HasDerivAt E D x ∧ 2 * E x ≤ x * D) :
    E r / r ^ 2 ≤ E R / R ^ 2 := by
  apply sub_nonneg.mp
  rw [← hc.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hle
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with x hx hmem
  obtain ⟨D,hD,hf⟩ := hx
  exact quotient (hr.trans_le hmem.1) hD hf

/-- Compactness and gluing are explicit PDE inputs. The comparison radius may
depend on the sequence. Only one radius in the band is needed. -/
def LimitTest (S : Set (ℝ → ℝ)) : Prop :=
  ∀ u : ℕ → ℝ → ℝ, (∀ n, u n ∈ S) → (∀ n, 0 < u n 1) →
    Tendsto (fun n => u n 1) atTop (𝓝 0) →
    ∃ r ∈ Icc (1 / 64 : ℝ) (1 / 32), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ L : ℝ, L ≤ r ^ 2 ∧ Tendsto (fun n => u (φ n) r / u (φ n) 1) atTop (𝓝 L)

theorem improve {S : Set (ℝ → ℝ)} (ht : LimitTest S)
    (hm : ∀ f ∈ S, MonotoneOn f (Icc 0 1)) :
    ∃ ε > (0 : ℝ), ∀ f ∈ S, 0 < f 1 → f 1 ≤ ε → f (1 / 64) ≤ f 1 / 512 := by
  by_contra! h
  obtain ⟨a,_,ha,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu hp hb hbad using fun n => h (a n) (ha n)
  have ht0 : Tendsto (fun n => u n 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => (hp n).le) hb
  obtain ⟨r,⟨hr,hR⟩,φ,_,L,hL,htL⟩ := ht u hu hp ht0
  have hlow : 1 / 512 ≤ L := by
    apply ge_of_tendsto htL
    refine Eventually.of_forall fun n => ?_
    rw [le_div_iff₀ (hp _)]
    have hh := hm _ (hu (φ n)) (show (1 / 64 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show r ∈ Icc 0 1 by constructor <;> linarith) hr
    linarith [hbad (φ n)]
  nlinarith

theorem iterate {d : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (h : d 0 ≤ ε)
    (step : ∀ n, d n ≤ ε → d (n + 1) ≤ d n / 8) (n : ℕ) :
    d n ≤ ε * (1 / 8) ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hn : (1 / 8 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h' := step n (ih.trans (by nlinarith))
    rw [pow_succ]
    linarith

theorem shell {p L C : ℝ} (hc : 0 ≤ C)
    (h : ∀ η : ℝ, 0 < η → η < 1 / 2 →
      ∀ e : ℝ, 0 < e → p ≤ L + C * η + e / η) : p ≤ L := by
  by_contra! hh
  let η := min (1 / 4) ((p - L) / (4 * (C + 1)))
  have hp : 0 < p - L := sub_pos.mpr hh
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb : η * (4 * (C + 1)) ≤ p - L :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h1 := h η hη hη' ((p - L) / 4 * η) (by positivity)
  rw [mul_div_cancel_right₀ _ hη.ne'] at h1
  nlinarith

end RotationAxisDecay
