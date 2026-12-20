module

public import LeanSmallProblems.CHSH.Balance
public import LeanSmallProblems.CHSH.Operator

/-!
# Four independent axes: a strict, quantitative gap

The perturbations are t and t². The four-volume contributes at order t³,
whereas the first pair's order t² cost cancels exactly. The operator result
uses an explicit second-moment certificate, not a numerical spectral bound.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Volume

section Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rotate the two columns of a rank-two frame. -/
lemma rotate (u v e : V) (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    {q : ℝ} (hq : 0 < q) (len : ⟪u, e⟫ ^ 2 + ⟪v, e⟫ ^ 2 = 2 * q ^ 2) :
    let a := (⟪u, e⟫ / 2) • u + (⟪v, e⟫ / 2) • v
    let c := (-⟪v, e⟫ / (2 * q)) • u + (⟪u, e⟫ / (2 * q)) • v
    ⟪a, e⟫ = q ^ 2 ∧ ⟪c, e⟫ = 0 ∧ ⟪a, a⟫ + q ^ 2 * ⟪c, c⟫ = q ^ 2 := by
  intro a c
  simp only [a, c, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hu, hv, real_inner_comm u v]
  refine ⟨by linarith, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith only [len]

/-- Cancellation of the full quadratic penalty in the first tilt. -/
lemma cancel (a b c : V) (hc : ⟪c, a + b⟫ = 0)
    (h : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫) :
    ⟪a, a⟫ * ⟪c, c⟫ - ⟪a, c⟫ ^ 2 + ⟪b, c⟫ ^ 2 = ⟪a, b⟫ * (1 - ⟪c, c⟫) := by
  rw [inner_add_right, real_inner_comm a c, real_inner_comm b c] at hc
  rw [inner_add_right] at h
  linarith only [h, congrArg (fun x => x * (⟪a, c⟫ - ⟪b, c⟫)) hc]

/-- The scalar part of the square of the centred squared Hamiltonian. -/
def rad (a b u v : V) : ℝ :=
  ⟪a, b⟫ ^ 2 + ⟪a, v⟫ ^ 2 + ⟪b, u⟫ ^ 2 + ⟪u, v⟫ ^ 2 +
    (⟪a, a⟫ * ⟪u, u⟫ - ⟪a, u⟫ ^ 2) + (⟪b, b⟫ * ⟪v, v⟫ - ⟪b, v⟫ ^ 2)

lemma rad_lower (a b c d : V) (t : ℝ) (hc : ⟪c, a + b⟫ = 0)
    (h : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫) :
    ⟪a, b⟫ ^ 2 + t ^ 2 * (⟪a, b⟫ * (1 - ⟪c, c⟫)) ≤ rad a b (t • c) (t ^ 2 • d) := by
  rw [← cancel a b c hc h]
  have cs := real_inner_mul_inner_self_le b (t ^ 2 • d)
  have x := sq_nonneg ⟪a, t ^ 2 • d⟫
  have y := sq_nonneg ⟪t • c, t ^ 2 • d⟫
  simp only [rad, real_inner_smul_left, real_inner_smul_right] at *
  linarith only [cs, x, y]

end Geometry

/-- A usable scale even when the volume is arbitrarily small. -/
lemma scale {vol : ℝ} (hv : 0 < vol) :
    let t := vol / (2 + 2 * vol)
    0 < t ∧ t ≤ 1 / 2 ∧ 2 * t < vol := by
  have hp : 0 < 2 + 2 * vol := by positivity
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith),
    by rw [← mul_div_assoc]; exact (div_lt_iff₀ hp).mpr (by nlinarith)⟩

lemma cubic {S C D t vol r : ℝ} (hs' : S ≤ 1)
    (hc : 0 ≤ C) (hc' : C ≤ 1) (hd : 0 ≤ D)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hv : 2 * t < vol)
    (hr : S ^ 2 + t ^ 2 * (S * (1 - C)) + 2 * t ^ 3 * vol ≤ r) :
    1 + t ^ 2 + 3 * t ^ 4 < 1 - 2 * S + t ^ 2 * C + t ^ 4 * D + 2 * Real.sqrt r := by
  let x := (t ^ 2 * (1 - C) + 3 * t ^ 4) / 2
  have hx : 0 ≤ x := by unfold x; have := sub_nonneg.mpr hc'; positivity
  have hxx : x ≤ t ^ 2 := by
    have h2 := pow_le_pow_left₀ ht.le ht' 2
    unfold x
    nlinarith only [sq_nonneg t, mul_nonneg (sq_nonneg t) hc,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  have b : (S + x) ^ 2 < r := by
    have h := pow_le_pow_left₀ hx hxx 2
    unfold x at *
    linarith only [h, hr, mul_le_mul_of_nonneg_right hs' (show 0 ≤ t ^ 4 by positivity),
      mul_lt_mul_of_pos_left hv (show 0 < t ^ 3 by positivity)]
  have hh : S + x < Real.sqrt r := by
    by_contra! he
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [Real.sq_sqrt ((sq_nonneg _).trans b.le)] at hh
    exact (not_lt_of_ge hh) b
  unfold x at hh
  linarith only [hh, mul_nonneg (show 0 ≤ t ^ 4 by positivity) hd]

section Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma eigen_of_square (N : Op H) {v : H} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hs : N (N v) = r • v) :
    ∃ z : H, ⟪z, z⟫ = 1 ∧ ⟪z, N z⟫ ^ 2 = r := by
  have aux : ∃ w : H, w ≠ 0 ∧ ∃ t : ℝ, N w = t • w ∧ t ^ 2 = r := by
    by_cases h : N v + Real.sqrt r • v = 0
    · refine ⟨v, hv, -Real.sqrt r, ?_, ?_⟩
      · rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left h
      · rw [neg_sq, Real.sq_sqrt hr.le]
    · refine ⟨_, h, Real.sqrt r, ?_, Real.sq_sqrt hr.le⟩
      rw [map_add, hs, map_smul, smul_add, smul_smul, Real.mul_self_sqrt hr.le, add_comm]
  obtain ⟨w, hw, t, ht, ht'⟩ := aux
  let z := ‖w‖⁻¹ • w
  have hz : ⟪z, z⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow]
  have he : N z = t • z := by
    unfold z
    rw [map_smul, ht, smul_comm]
  exact ⟨z, hz, by rw [he, real_inner_smul_right, hz, mul_one, ht']⟩

/-- Only one vector in the positive four-volume sector is required. -/
theorem moment (N R : Op H) (v : H) (hv : ⟪v, v⟫ = 1) (hz : ⟪v, R v⟫ = 0)
    {k r : ℝ} (hr : 0 < r) (hs : R (R v) = r • v)
    (hsq : ∀ x, N (N x) = k • x + (2 : ℝ) • R x)
    (hk : 0 < k + 2 * Real.sqrt r) :
    ∃ z : H, ⟪z, z⟫ = 1 ∧ ⟪z, N z⟫ ^ 2 = k + 2 * Real.sqrt r := by
  let w := R v + Real.sqrt r • v
  have hw : w ≠ 0 := by
    have h : ⟪v, w⟫ = Real.sqrt r := by
      simp only [w, inner_add_right, hz, real_inner_smul_right, hv, mul_one, zero_add]
    intro he
    rw [he, inner_zero_right] at h
    exact (Real.sqrt_pos.2 hr).ne h
  have h : R w = Real.sqrt r • w := by
    unfold w
    rw [map_add, hs, map_smul, smul_add, smul_smul, Real.mul_self_sqrt hr.le, add_comm]
  apply eigen_of_square N hw hk
  rw [hsq, h, smul_smul, add_smul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def base (a b u v : V) : ℝ := ⟪a, a⟫ + ⟪b, b⟫ + ⟪u, u⟫ + ⟪v, v⟫

/-- From the two moment identities for a Clifford Hamiltonian to a strict gap.
The geometric assumptions describe the rotated first pair and the top eigenvector a + b. -/
theorem gain (a b c d : V) (he : ⟪a + b, a + b⟫ = 1) (hc : ⟪c, a + b⟫ = 0)
    (hp : 0 < ⟪a, a + b⟫) (h : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫)
    {vol : ℝ} (hvol : 0 < vol) (N R : Op H) (v : H) (hv : ⟪v, v⟫ = 1)
    (hz : ⟪v, R v⟫ = 0) :
    let t := vol / (2 + 2 * vol)
    R (R v) = (rad a b (t • c) (t ^ 2 • d) + 2 * t ^ 3 * vol) • v →
    (∀ x, N (N x) = base a b (t • c) (t ^ 2 • d) • x + (2 : ℝ) • R x) →
    ∃ z : H, ⟪z, z⟫ = 1 ∧ 1 + t ^ 2 + 3 * t ^ 4 < ⟪z, N z⟫ ^ 2 := by
  intro t hs hsq
  let r := rad a b (t • c) (t ^ 2 • d) + 2 * t ^ 3 * vol
  obtain ⟨ht, ht', lt⟩ := scale hvol
  have hC : ⟪c, c⟫ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, real_inner_self_nonneg (x := a)]
  have hS : 0 ≤ ⟪a, b⟫ := by
    have g := mul_nonneg hp.le (real_inner_self_nonneg (x := c))
    rw [inner_add_right] at h g
    linarith
  simp only [inner_add_left, inner_add_right, real_inner_comm a b] at he
  have hS' : ⟪a, b⟫ ≤ 1 := by
    linarith only [he, real_inner_self_nonneg (x := a), real_inner_self_nonneg (x := b)]
  have hr : ⟪a, b⟫ ^ 2 + t ^ 2 * (⟪a, b⟫ * (1 - ⟪c, c⟫)) + 2 * t ^ 3 * vol ≤ r :=
    add_le_add_left (rad_lower a b c d t hc h) _
  have pos : 0 < r := by
    have hh := sub_nonneg.mpr hC
    apply lt_of_lt_of_le _ hr
    unfold t
    positivity
  have hh := cubic hS' real_inner_self_nonneg hC (real_inner_self_nonneg (x := d)) ht ht' lt hr
  have hk : 1 + t ^ 2 + 3 * t ^ 4 < base a b (t • c) (t ^ 2 • d) + 2 * Real.sqrt r := by
    simp only [base, real_inner_smul_left, real_inner_smul_right]
    unfold t at *
    linarith only [hh, he]
  obtain ⟨z, hu, eq⟩ := moment N R v hv hz pos hs hsq (lt_trans (by positivity) hk)
  exact ⟨z, hu, hk.trans_eq eq.symm⟩
end Spectral

section Score
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type*} [Fintype I] {n : I → V} {μ : I → ℝ}

/-- The normalized score bound against every choice of the active party. -/
theorem branch_bound (hm : ∀ i, 0 < μ i)
    (hM : ∀ x : V, ∑ i, μ i * ⟪n i, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    (k : I → Prop) [DecidablePred k] (hk : ∑ i, (if k i then μ i else 0) ≤ 1)
    {s : I → ℝ} {r : V} (hs : Balance.Branch n k s r) (w : I → ℝ) :
    (∑ i, w i * s i) ^ 2 ≤ ∑ i, (w i) ^ 2 / μ i := by
  let p := fun i => w i / Real.sqrt (μ i)
  let q := fun i => s i * Real.sqrt (μ i)
  have h1 (i : I) : p i * q i = w i * s i := by
    have h := Real.sqrt_pos.2 (hm i)
    unfold p q
    field_simp
  have h2 (i : I) : p i ^ 2 = w i ^ 2 / μ i := by
    unfold p
    rw [div_pow, Real.sq_sqrt (hm i).le]
  have h3 (i : I) : q i ^ 2 = μ i * s i ^ 2 := by
    unfold q
    rw [mul_pow, Real.sq_sqrt (hm i).le, mul_comm]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  simp only [h1, h2, h3] at cs
  exact cs.trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hm i).le)
    (Balance.weighted μ (fun i => (hm i).le) hM hk hs))

end Score

/-- A common attenuation of all scores still violates the branch bound. -/
theorem robust {t s : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hs : 1 + t ^ 2 + 3 * t ^ 4 < s ^ 2) :
    1 + t ^ 2 + t ^ 4 < ((1 - t ^ 4 / 2) * s) ^ 2 := by
  have l : 1 + t ^ 2 + 3 * t ^ 4 < 2 := by
    linarith only [pow_le_pow_left₀ ht.le ht' 2, pow_le_pow_left₀ ht.le ht' 4]
  have h : 0 ≤ 1 - t ^ 4 := by linarith only [pow_le_pow_left₀ ht.le ht' 4]
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hs.le h,
    mul_lt_mul_of_pos_left l (show 0 < t ^ 4 by positivity),
    mul_nonneg (sq_nonneg (t ^ 4)) (sq_nonneg s)]

end CHSH.Quantum.Volume
