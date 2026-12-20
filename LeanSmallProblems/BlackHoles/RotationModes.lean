module
public import LeanSmallProblems.BlackHoles.RotationSystem

/-!
# No decaying regular zero modes of the static axial linearization

Here r is the Weyl radial coordinate outside a horizon r = h. The endpoint
assumptions are stated on the boundary pairing. See notes/rotation-orders.md
for the projection from the field equations and the endpoint estimates.
-/
@[expose] public section
noncomputable section
namespace RotationModes
open Set Filter Topology

variable {h k e : ℝ} {P E : ℝ → ℝ}

def Ends (h : ℝ) (P : ℝ → ℝ) :=
  Tendsto P (𝓝[>] h) (𝓝 0) ∧ Tendsto P atTop (𝓝 0)

theorem zero_energy (hb : Ends h P) (hd : ∀ r, h < r → HasDerivAt P (E r) r)
    (hp : ∀ r, h < r → 0 ≤ E r) {r : ℝ} (hr : h < r) : E r = 0 := by
  have hm : MonotoneOn P (Ioi h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := E) (convex_Ioi h)
      (fun r h' => (hd r h').continuousAt.continuousWithinAt)
    · rw [interior_Ioi]
      exact fun r h' => (hd r h').hasDerivWithinAt
    · rw [interior_Ioi]; exact hp
  have hz : P =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    apply le_antisymm
    · apply ge_of_tendsto hb.2
      filter_upwards [eventually_gt_atTop t] with s hs
      exact hm ht (lt_trans ht hs) hs.le
    · apply le_of_tendsto hb.1
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact hm hs.1 ht hs.2.le
  exact (hd r hr).unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq hz)

variable {Δ a u c U C : ℝ → ℝ}

theorem background {q r : ℝ} (hh : 0 < h) (hq : 0 ≤ q) (hr : h < r)
    (he : e ^ 2 = q * (h + q)) :
    0 < r * (r - h) ∧ 0 < 1 / (r + q) ^ 2 ∧ 1 / (r + q) ^ 2 * e ^ 2 < 1 := by
  have := hh.trans hr
  have := sub_pos.mpr hr
  refine ⟨by positivity, by positivity, ?_⟩
  rw [he, one_div, inv_mul_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr.le hq]

/-- Even monopole, including a vanishing electric charge. -/
theorem monopole (hp : ∀ r, h < r → 0 < Δ r ∧ 0 ≤ a r)
    (du : ∀ r, h < r → HasDerivAt u (U r / Δ r) r)
    (dU : ∀ r, h < r → HasDerivAt U (a r * u r) r)
    (hb : Ends h (fun r => u r * U r)) (hinf : Tendsto u atTop (𝓝 0)) :
    ∀ r, h < r → u r = 0 := by
  have hz (r : ℝ) (hr : h < r) : U r = 0 := by
    have H := zero_energy (E := fun r => U r ^ 2 / Δ r + a r * u r ^ 2) hb
      (fun s hs => by
        convert (du s hs).fun_mul (dU s hs) using 1
        ring) (fun s hs => by obtain ⟨_, _⟩ := hp s hs; positivity) hr
    by_contra hn
    obtain ⟨_, _⟩ := hp r hr
    exact (show 0 < U r ^ 2 / Δ r + a r * u r ^ 2 by positivity).ne' H
  have hm (v : ℝ → ℝ) (hd : ∀ r, h < r → HasDerivAt v 0 r)
      (hl : Tendsto v atTop (𝓝 0)) (r : ℝ) (hr : h < r) : v r ≤ 0 := by
    have hm : MonotoneOn v (Ioi h) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Ioi h)
        (fun r h' => (hd r h').continuousAt.continuousWithinAt)
      · rw [interior_Ioi]; exact fun r h' => (hd r h').hasDerivWithinAt
      · exact fun _ _ => le_rfl
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop r] with s hs
    exact hm hr (hr.trans hs) hs.le
  have hd (r : ℝ) (hr : h < r) : HasDerivAt u 0 r := by simpa [hz r hr] using du r hr
  intro r hr
  exact le_antisymm (hm u hd hinf r hr) (neg_nonpos.mp (hm (fun s => -u s)
    (fun s hs => by simpa using (hd s hs).fun_neg) (by simpa using hinf.neg) r hr))

/-- Even sector for k = ℓ(ℓ+1), ℓ ≥ 1. One independent block per field. -/
theorem even_mode (hk : 2 ≤ k)
    (hp : ∀ r, h < r → 0 < Δ r ∧ 0 < a r ∧ a r * e ^ 2 < 1)
    (du : ∀ r, h < r → HasDerivAt u (U r / Δ r) r)
    (dc : ∀ r, h < r → HasDerivAt c (C r / (Δ r * a r)) r)
    (dU : ∀ r, h < r → HasDerivAt U
      ((k + 2 * a r * e ^ 2) * u r + 4 * a r * e * k * c r) r)
    (dC : ∀ r, h < r → HasDerivAt C (a r * (k * c r + e * u r)) r)
    (hb : Ends h (fun r => u r * U r + 4 * k * (c r * C r))) :
    ∀ r, h < r → u r = 0 ∧ c r = 0 := by
  have hk' : 0 < k := by linarith
  let E := fun r => U r ^ 2 / Δ r + 4 * k * C r ^ 2 / (Δ r * a r) +
    (k - 2 * a r * e ^ 2) * u r ^ 2 + 4 * a r * (k * c r + e * u r) ^ 2
  have hd (r : ℝ) (hr : h < r) : HasDerivAt
      (fun s => u s * U s + 4 * k * (c s * C s)) (E r) r := by
    convert ((du r hr).fun_mul (dU r hr)).fun_add
      (((dc r hr).fun_mul (dC r hr)).const_mul (4 * k)) using 1
    unfold E
    ring
  have ht (r : ℝ) (hr : h < r) : 0 < k - 2 * a r * e ^ 2 := by linarith [(hp r hr).2.2]
  intro r hr
  have hz := zero_energy hb hd (fun s hs => by
    obtain ⟨_, _, _⟩ := hp s hs
    have := ht s hs
    unfold E
    positivity) hr
  obtain ⟨_, _, _⟩ := hp r hr
  have := ht r hr
  have hu : u r = 0 := by
    by_contra hn
    exact (show 0 < E r by unfold E; positivity).ne' hz
  refine ⟨hu, ?_⟩
  by_contra hn
  exact (show 0 < E r by unfold E; rw [hu, mul_zero, add_zero]; positivity).ne' hz

variable {ι : Type*} [Fintype ι]

def twist (p z : ι → ℝ) (k : ℝ) (b : ι → ℝ → ℝ) (d : ℝ → ℝ) (r : ℝ) :=
  (k - 2) * d r + 4 * ∑ i, p i * z i * b i r

/-- Odd sector. The twist mode is absent at ℓ = 1, where d = D = 0.
The scaled equation for D includes this case without dividing by k - 2. -/
theorem odd_mode {p z : ι → ℝ} {b B m : ι → ℝ → ℝ} {d D g : ℝ → ℝ}
    (hk : 2 ≤ k) (hp : ∀ i, 0 < p i)
    (hw : ∀ r, h < r → 0 < Δ r ∧ 0 < g r ∧ ∀ i, 0 < m i r)
    (db : ∀ r, h < r → ∀ i, HasDerivAt (b i) (B i r / (Δ r * m i r)) r)
    (dB : ∀ r, h < r → ∀ i, HasDerivAt (B i)
      (k * m i r * b i r + g r * z i * twist p z k b d r) r)
    (dd : ∀ r, h < r → HasDerivAt d (D r / (Δ r * g r)) r)
    (dD : ∀ r, h < r → HasDerivAt (fun s => (k - 2) * D s)
      ((k - 2) * g r * twist p z k b d r) r)
    (hb : Ends h (fun r =>
      (∑ i, 4 * p i * (b i r * B i r)) + d r * ((k - 2) * D r))) :
    ∀ r, h < r → (∀ i, b i r = 0) ∧ (k - 2) * d r = 0 := by
  have hk' : 0 < k := by linarith
  have h2 := sub_nonneg.mpr hk
  let term := fun i r => 4 * p i * (B i r ^ 2 / (Δ r * m i r) + k * m i r * b i r ^ 2)
  let E := fun r => (∑ i, term i r) + (k - 2) * D r ^ 2 / (Δ r * g r) +
    g r * twist p z k b d r ^ 2
  have hn (r : ℝ) (hr : h < r) (i : ι) : 0 ≤ term i r := by
    obtain ⟨_, _, hm⟩ := hw r hr
    have := hm i
    have := hp i
    unfold term
    positivity
  have hd (r : ℝ) (hr : h < r) : HasDerivAt
      (fun s => (∑ i, 4 * p i * (b i s * B i s)) + d s * ((k - 2) * D s)) (E r) r := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((db r hr i).fun_mul (dB r hr i)).const_mul (4 * p i)
    convert hs.fun_add ((dd r hr).fun_mul (dD r hr)) using 1
    have he : g r * twist p z k b d r ^ 2 =
        g r * twist p z k b d r * ((k - 2) * d r) +
        ∑ i, 4 * g r * twist p z k b d r * (p i * z i * b i r) := by
      rw [← Finset.mul_sum]
      unfold twist
      ring
    unfold E
    rw [he, add_comm (g r * twist p z k b d r * _), add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by unfold term; ring
    · ring
  intro r hr
  have hz := zero_energy hb hd (fun s hs => by
    obtain ⟨_, _, _⟩ := hw s hs
    unfold E
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hn s hs i)
      (by positivity)) (by positivity)) hr
  obtain ⟨_, _, hm⟩ := hw r hr
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => hn r hr i
  have hz' : ∀ i, b i r = 0 := by
    intro i
    by_contra hi
    have := hp i
    have := hm i
    have hs := lt_of_lt_of_le (show 0 < term i r by unfold term; positivity)
      (Finset.single_le_sum (f := fun j => term j r) (fun j _ => hn r hr j) (Finset.mem_univ i))
    exact (show 0 < E r by unfold E; positivity).ne' hz
  refine ⟨hz', ?_⟩
  by_contra hd'
  have ht : twist p z k b d r ≠ 0 := by simpa [twist, hz'] using hd'
  exact (show 0 < E r by unfold E; positivity).ne' hz

/-- A common weight exponent for the horizon-regular and decaying spaces.
It exceeds 1/2, so even the unweighted radial boundary pairing goes to zero. -/
def δ : ℝ := 8 / 15
def barrier (r : ℝ) := r ^ (-δ)

theorem barrier_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt barrier (-δ * barrier r / r) r ∧
    HasDerivAt (fun x => -δ * barrier x / x) (δ * (δ + 1) * barrier r / r ^ 2) r := by
  have hd : HasDerivAt barrier (-δ * barrier r / r) r := by
    convert (hasDerivAt_id' r).rpow_const (p := -δ) (.inl hr.ne') using 1
    · rfl
    unfold barrier
    rw [Real.rpow_sub_one hr.ne']
    ring
  refine ⟨hd, ?_⟩
  convert (hd.const_mul (-δ)).fun_div (hasDerivAt_id' r) hr.ne' using 1
  field_simp
  ring

theorem drift_bound {r : ℝ} {p q : ι → ℝ} (hr : 0 < r)
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) :
    let L := -4 * ∑ i, p i * (r / (r + q i));
    -4 ≤ L ∧ ∀ i, -4 ≤ L + 2 * r / (r + q i) ∧ -4 ≤ -2 * r / (r + q i) := by
  have hle (i : ι) : r / (r + q i) ≤ 1 :=
    (div_le_one (by linarith [hq i])).mpr (by linarith [hq i])
  have hs : ∑ i, p i * (r / (r + q i)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hp i).le (hle i)) ht.le
  dsimp only
  refine ⟨by linarith, fun i => ⟨?_, ?_⟩⟩
  · have := hq i
    linarith [show 0 < 2 * r / (r + q i) by positivity]
  · rw [mul_div_assoc]
    linarith [hle i]

/-- Strict supersolution for all four diagonal operators. b is the radial
logarithmic derivative of the multiplier and V is the nonnegative potential. -/
theorem barrier_bound {r b V : ℝ} (hh : 0 < h) (hr : h ≤ r)
    (hc : b = 0 ∧ 0 ≤ V ∨ -4 ≤ r * b ∧ 2 ≤ V) :
    r * (r - h) * (δ * (δ + 1) * barrier r / r ^ 2) +
      (2 * r - h + r * (r - h) * b) * (-δ * barrier r / r) - V * barrier r ≤
      -(1 / 10 : ℝ) * barrier r := by
  have hr' := hh.trans_le hr
  have hw : 0 < barrier r := Real.rpow_pos_of_pos hr' _
  have hl : 0 ≤ 1 - h / r := sub_nonneg.mpr ((div_le_one hr').mpr hr)
  rw [show r * (r - h) * (δ * (δ + 1) * barrier r / r ^ 2) +
      (2 * r - h + r * (r - h) * b) * (-δ * barrier r / r) - V * barrier r =
      (δ * (δ - 1) - δ ^ 2 * (h / r) - δ * (1 - h / r) * (r * b) - V) *
      barrier r by field_simp; ring]
  apply mul_le_mul_of_nonneg_right _ hw.le
  unfold δ
  rcases hc with ⟨rfl, hv⟩ | ⟨hb, hv⟩
  · simp only [mul_zero]; linarith [div_pos hh hr']
  · linarith [div_pos hh hr', mul_le_mul_of_nonneg_left hb hl]

/-- Coefficient of J² in log(X/X₀) for Kerr at fixed horizon rod length h. -/
def kerr (h r y : ℝ) := 4 / h ^ 2 *
  (2 / (h * r) + 1 / r ^ 2 + h * (1 - y ^ 2) / r ^ 3)

/-- Independent vacuum check on the twist normalization in the nonlinear equation. -/
theorem kerr_second {r y : ℝ} (hh : 0 < h) (hr : 0 < r) :
    deriv (fun s => s * (s - h) * deriv (fun x => kerr h x y) s) r +
    deriv (fun t => (1 - t ^ 2) * deriv (kerr h r) t) y =
      -36 * (1 - y ^ 2) / r ^ 4 := by
  let f := fun s : ℝ => 4 / h ^ 2 *
    (-(2 / h) / s ^ 2 - 2 / s ^ 3 - 3 * h * (1 - y ^ 2) / s ^ 4)
  let g := fun t : ℝ => 4 / h ^ 2 * (-2 * h * t / r ^ 3)
  have hf (s : ℝ) (hs : 0 < s) : HasDerivAt (fun x => kerr h x y) (f s) s := by
    unfold kerr
    have d := hasDerivAt_id' s
    convert ((((hasDerivAt_const s (2 : ℝ)).fun_div (d.const_mul h) (by positivity)).fun_add
      ((hasDerivAt_const s (1 : ℝ)).fun_div (d.fun_pow 2) (by positivity))).fun_add
      ((hasDerivAt_const s (h * (1 - y ^ 2))).fun_div (d.fun_pow 3)
        (by positivity))).const_mul (4 / h ^ 2)
      using 1
    unfold f
    field_simp
    ring
  have hg (t : ℝ) : HasDerivAt (kerr h r) (g t) t := by
    convert ((((((hasDerivAt_id' t).fun_pow 2).const_sub 1).const_mul h).div_const
      (r ^ 3)).const_add (2 / (h * r) + 1 / r ^ 2)).const_mul (4 / h ^ 2) using 1
    · rfl
    unfold g
    ring
  have he : (fun s => s * (s - h) * deriv (fun x => kerr h x y) s) =ᶠ[𝓝 r]
      (fun s => s * (s - h) * f s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [(hf s hs).deriv]
  have d := hasDerivAt_id' r
  have df := ((((hasDerivAt_const r (-(2 / h))).fun_div (d.fun_pow 2) (by positivity)).fun_sub
    ((hasDerivAt_const r (2 : ℝ)).fun_div (d.fun_pow 3) (by positivity))).fun_sub
    ((hasDerivAt_const r (3 * h * (1 - y ^ 2))).fun_div (d.fun_pow 4)
      (by positivity))).const_mul (4 / h ^ 2)
  have dy := hasDerivAt_id' y
  have dg := ((dy.const_mul (-2 * h)).div_const (r ^ 3)).const_mul (4 / h ^ 2)
  rw [he.deriv_eq, ((d.fun_mul (d.sub_const h)).fun_mul df).deriv,
    show deriv (kerr h r) = g from funext fun t => (hg t).deriv,
    (((dy.fun_pow 2).const_sub 1).fun_mul dg).deriv]
  field_simp
  ring

end RotationModes
