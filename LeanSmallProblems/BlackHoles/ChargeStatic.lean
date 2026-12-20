module
public import LeanSmallProblems.BlackHoles.ChargeEnvelope

/-! Complete static region for arbitrary finite charge count, and zero-temperature
boundary of the normalized algebraic model. -/

@[expose] public section
noncomputable section
namespace ManyChargeHeat
open Finset RotatingHeat
variable {ι : Type*} [Fintype ι] {z u : ℝ}

theorem Data.static_values (D : Data ι) :
    D.Z 0 = D.A⁻¹ ∧ D.Y 0 = (1 + 1 / D.g) / (2 * D.A) ∧
    (D.Y 0 = 1 ↔ ∀ i j, D.X i = D.X j) := by
  obtain ⟨_, _, ht, hy, _⟩ := D.reduction (c := 1) one_pos le_rfl (J := 0) (by ring)
  have ha := D.Apos
  have he : D.F 1 = (2 * D.A) ^ 2 := by unfold Data.F; ring
  rw [ht, hy, D.static.2]
  simp [Data.zeta, Data.response, he, Real.sqrt_sq (by positivity : 0 ≤ 2 * D.A)]
  field_simp

theorem Data.static_le (D : Data ι) : D.Y 0 ≤ 1 := by
  have h := D.reduction (c := 1) one_pos le_rfl (J := 0) (by ring)
  exact h.2.2.2.1.le.trans D.static.1

theorem Data.static_min (D : Data ι) (hn : 2 ≤ Fintype.card ι)
    (hp : ∀ i, D.p i = (Fintype.card ι : ℝ)⁻¹) :
    lower (Fintype.card ι) (D.Z 0) ≤ D.Y 0 := by
  obtain ⟨_, _, ht, hy, _⟩ := D.reduction (c := 1) one_pos le_rfl (J := 0) (by ring)
  rw [ht, hy]
  exact D.lower_bound hn hp zero_le_one le_rfl

variable [Nonempty ι]

theorem charges_X (X : ι → ℝ) (hx : ∀ i, 1 ≤ X i) (i : ι) :
    (charges (fun j => √(4 * X j * (X j - 1)))).X i = X i := by
  have h := hx i
  have hp : 0 ≤ 4 * X i * (X i - 1) := by nlinarith
  dsimp [charges]
  rw [Real.sq_sqrt hp, show 1 + 4 * X i * (X i - 1) = (2 * X i - 1) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

theorem static_path (hn : 2 ≤ Fintype.card ι) (i₀ : ι) (hu : 1 ≤ u) :
    ∃ f : ℝ → Data ι, (∀ t ∈ Set.Icc 1 u, ∃ Q, f t = charges Q ∧ (f t).A = u) ∧
      ContinuousOn (fun t => (f t).Y 0) (Set.Icc 1 u) ∧
      (f 1).Y 0 = lower (Fintype.card ι) u⁻¹ ∧ (f u).Y 0 = 1 := by
  classical
  let n := Fintype.card ι
  let X : ℝ → ι → ℝ := fun t i => t * (if i = i₀ then (u / t) ^ n else 1)
  let f := fun t => charges (fun i => √(4 * X t i * (X t i - 1)))
  have hu' : 0 < u := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx (t : ℝ) (ht : t ∈ Set.Icc 1 u) (i : ι) : 1 ≤ X t i := by
    have ht' : 0 < t := by linarith [ht.1]
    unfold X
    split
    · exact one_le_mul_of_one_le_of_one_le ht.1 (one_le_pow₀ ((one_le_div ht').mpr ht.2))
    · simpa using ht.1
  have he (t : ℝ) (ht : t ∈ Set.Icc 1 u) (i : ι) : (f t).X i = X t i :=
    charges_X (X t) (hx t ht) i
  have hw (t : ℝ) (i : ι) : (f t).p i = (n : ℝ)⁻¹ := rfl
  have hA (t : ℝ) (ht : t ∈ Set.Icc 1 u) : (f t).A = u := by
    have ht' : 0 < t := by linarith [ht.1]
    unfold Data.A
    have hid (i : ι) : (f t).X i ^ (f t).p i =
        t ^ (n : ℝ)⁻¹ * (if i = i₀ then u / t else 1) := by
      rw [he t ht, hw]
      unfold X
      split
      · rw [Real.mul_rpow ht'.le (by positivity),
          Real.pow_rpow_inv_natCast (by positivity) (by omega)]
      · simp
    simp_rw [hid]
    rw [prod_mul_distrib, prod_const, card_univ, Real.rpow_inv_natCast_pow ht'.le
      (by omega), prod_ite_eq', ite_eq_left (mem_univ _)]
    field_simp
  refine ⟨f, fun t ht => ⟨_, rfl, hA t ht⟩, ?_, ?_, ?_⟩
  · have hg : ContinuousOn (fun t => (f t).g) (Set.Icc 1 u) := by
      apply continuousOn_finsetSum
      intro i _
      refine ContinuousOn.congr (f := fun t => (n : ℝ)⁻¹ * (2 * X t i - 1)⁻¹) ?_ ?_
      · intro t ht
        have ht' : 0 < t := by linarith [ht.1]
        have hp : 0 < 2 * X t i - 1 := by linarith [hx t ht i]
        have hX : ContinuousAt (fun s => X s i) t := by
          unfold X
          split <;> fun_prop (disch := positivity)
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := exact hp.ne')
      · intro t ht
        simp only [he t ht, hw]
    refine ContinuousOn.congr (f := fun t => (1 + 1 / (f t).g) / (2 * u)) ?_ ?_
    · fun_prop (disch := intro t _; exact (f t).g_bounds.1.ne')
    · intro t ht
      simp only [(f t).static_values.2.1, hA t ht]
  · have h1 : (1:ℝ) ∈ Set.Icc 1 u := ⟨le_rfl, hu⟩
    have hg : 1 - (f 1).g = (n : ℝ)⁻¹ * cost (u ^ n) := by
      unfold Data.g
      conv => lhs; lhs; rw [← (f 1).total]
      rw [← sum_sub_distrib, sum_eq_single_of_mem i₀ (mem_univ _) (fun i _ hi => by
        rw [he 1 h1]; norm_num [X, hi])]
      rw [he 1 h1, hw]
      simp [X, cost]
      ring
    rw [(f 1).static_values.2.1, hA 1 h1]
    have hp := (f 1).g_bounds.1
    have hr : 1 ≤ u ^ n := one_le_pow₀ hu
    have hd : 0 < 2 * u ^ n - 1 := by linarith
    have hh : u⁻¹ ^ n ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ hr
    have hden : 0 < denom n (u⁻¹ ^ n) :=
      lt_of_lt_of_le (by positivity : (0:ℝ) < n) (denom_ge hn hh)
    have heq : 1 / (f 1).g = 1 + excess n (u⁻¹ ^ n) := by
      rw [fraction hn hh, div_eq_div_iff hp.ne' hden.ne']
      unfold cost at hg
      field_simp at hg
      unfold denom
      rw [inv_pow]
      field_simp
      linarith
    rw [heq]
    change _ = lower n _
    unfold lower
    ring
  · rw [(f u).static_values.2.2]
    intro i j
    simp only [he u ⟨hu, le_rfl⟩, X, div_self hu'.ne', one_pow, ite_self]

theorem static_region (ι : Type*) [Fintype ι] [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (z y : ℝ) :
    (∃ Q : ι → ℝ, (charges Q).Z 0 = z ∧ (charges Q).Y 0 = y) ↔
    0 < z ∧ z ≤ 1 ∧ lower (Fintype.card ι) z ≤ y ∧ y ≤ 1 := by
  constructor
  · rintro ⟨Q, rfl, rfl⟩
    have hh := (charges Q).H_pos
    have h := (region ι hn _ _).mp ⟨Q, 0, by nlinarith, rfl, rfl⟩
    exact ⟨h.1, h.2.1, h.2.2.1, (charges Q).static_le⟩
  · rintro ⟨hz, hz', hl, hu⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h := (one_le_inv₀ hz).mpr hz'
    obtain ⟨f, hq, hc, h1, h2⟩ := static_path hn i₀ h
    rw [inv_inv] at h1
    rw [← h1] at hl
    have hy : y ≤ (f z⁻¹).Y 0 := h2.symm ▸ hu
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc h hc
      (show y ∈ Set.Icc _ _ from ⟨hl, hy⟩)
    obtain ⟨Q, eq, ha⟩ := hq t ht
    refine ⟨Q, ?_, eq ▸ he⟩
    rw [← eq, (f t).static_values.1, ha, inv_inv]

theorem four_charge_example :
    (∃ Q : Fin 4 → ℝ, (charges Q).Z 0 = 1 / 2 ∧ (charges Q).Y 0 = 109 / 188) ∧
    (109 : ℝ) / 188 < lower 2 (1 / 2) := by
  rw [static_region (Fin 4) (by simp)]
  norm_num [lower, excess, denom]

/-- At zero temperature we use the explicit response, not a ratio of derivatives
in the singular parameter u. -/
theorem zero_region (ι : Type*) [Fintype ι] [Nonempty ι] (hn : 2 ≤ Fintype.card ι)
    (y : ℝ) :
    (∃ Q : ι → ℝ, (charges Q).response 0 = y) ↔ 0 < y ∧ y ≤ √2 := by
  constructor
  · rintro ⟨Q, rfl⟩
    let D := charges Q
    have h := (D.main le_rfl zero_le_one).2.2.2.1
    have he : cap (D.zeta 0) = √2 := by
      have hs := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
      have hk : k 0 = √2 := by
        unfold k
        rw [show (0:ℝ) ^ 2 + 8 = (2 * √2) ^ 2 by
          nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)], Real.sqrt_sq (by positivity)]
        ring
      rw [show D.zeta 0 = 0 by simp [Data.zeta], cap, hk]
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    refine ⟨?_, h.trans_eq he⟩
    have hh := D.gap
    have hf := D.Fpos le_rfl zero_le_one
    have ha := D.Apos
    change 0 < D.response 0
    unfold Data.response
    norm_num
    positivity
  · rintro ⟨hy, hy'⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨Q, ha, hb, _⟩ := single hn i₀ ((one_le_div hy).mpr hy')
    refine ⟨Q, ?_⟩
    have ht : (√2 / y) ^ 2 = 2 / y ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have he : √((charges Q).F 0) = 2 / y := by
      rw [Real.sqrt_eq_iff_eq_sq ((charges Q).Fpos le_rfl zero_le_one).le (by positivity)]
      unfold Data.F
      rw [ha, hb, ht]
      field_simp
      ring
    unfold Data.response
    rw [he, ha, hb, ht]
    field_simp
    ring

theorem static_equality (Q : ι → ℝ) :
    (charges Q).Y 0 = 1 ↔ ∀ i j, Q i ^ 2 = Q j ^ 2 := by
  rw [(charges Q).static_values.2.2]
  constructor
  · intro he i j
    rw [← charge_sq Q i, ← charge_sq Q j, he i j]
  · intro he i j
    dsimp [charges]
    rw [he i j]

theorem one_static [Subsingleton ι] (Q : ι → ℝ) : (charges Q).Y 0 = 1 :=
  (static_equality Q).mpr fun i j => by rw [Subsingleton.elim i j]

theorem lower_formula (n : ℕ) (z : ℝ) :
    lower n z = z * (1 + (1 - z ^ n) / (2 * (n - 1 : ℝ) - (n - 2 : ℝ) * z ^ n)) := by
  unfold lower excess denom
  rw [show (n : ℝ) * (2 - z ^ n) - 2 * (1 - z ^ n) =
    2 * (n - 1 : ℝ) - (n - 2 : ℝ) * z ^ n by ring]
  ring

theorem lower_step {n : ℕ} (hn : 2 ≤ n) (hz : 0 < z) (hz' : z < 1) :
    lower (n + 1) z < lower n z := by
  have hpow (m : ℕ) : m * z ^ m * (1 - z) ≤ 1 - z ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, mul_nonneg (by positivity : 0 ≤ (m : ℝ) * z ^ m) (sq_nonneg (1 - z)),
        mul_nonneg (pow_pos hz m).le (sq_nonneg (1 - z))]
  have hm : 2 ≤ n + 1 := by omega
  have h1 := pow_lt_one₀ hz.le hz' (show n ≠ 0 by omega)
  have h2 := pow_lt_one₀ hz.le hz' (show n + 1 ≠ 0 by omega)
  have hd := (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega)).trans_le
    (denom_ge hn h1.le)
  have hd' := (show (0:ℝ) < ↑(n+1 : ℕ) by positivity).trans_le (denom_ge hm h2.le)
  have he : excess (n + 1) (z ^ (n + 1)) < excess n (z ^ n) := by
    unfold excess
    rw [div_lt_div_iff₀ hd' hd]
    unfold denom
    rw [Nat.cast_succ]
    have hh := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    rw [pow_succ] at hh ⊢
    linarith only [hh, hpow n]
  unfold lower
  exact mul_lt_mul_of_pos_left (by linarith) hz

theorem lower_rate {n : ℕ} (hn : 2 ≤ n) (hz : 0 < z) (hz' : z < 1) :
    z < lower n z ∧ lower n z ≤ z + z / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu := pow_lt_one₀ hz.le hz' (show n ≠ 0 by omega)
  have hd := denom_ge hn hu.le
  have he : 0 < excess n (z ^ n) := div_pos (by linarith) (hp.trans_le hd)
  have hf : excess n (z ^ n) ≤ 2 / n :=
    div_le_div₀ (by norm_num) (by linarith [pow_pos hz n]) hp hd
  unfold lower
  constructor
  · nlinarith
  · calc
      _ ≤ z * (1 + (2 / n) / 2) := mul_le_mul_of_nonneg_left (by linarith) hz.le
      _ = _ := by ring

end ManyChargeHeat
