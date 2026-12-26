module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # A missing nonextremal mass
The normalized scalar is u = T / (12/5). See notes/rotation-hole.md.
The only inputs to the exclusion are the exterior ODEs and boundary data.
-/
@[expose] public section
noncomputable section
namespace RotationFloorHole
open Set Filter Topology

theorem increasing {f g : ℝ → ℝ}
    (d : ∀ x ≥ 0, HasDerivAt f (g x) x) (p : ∀ x ≥ 0, 0 ≤ g x) :
    MonotoneOn f (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := g)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => p x (interior_subset hx))

theorem decreasing {f g : ℝ → ℝ}
    (d : ∀ x ≥ 0, HasDerivAt f (g x) x) (p : ∀ x ≥ 0, g x ≤ 0) :
    AntitoneOn f (Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f' := g)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => p x (interior_subset hx))

def cut (t : ℝ) := (max (t - 1) 0) ^ 2

theorem cutDeriv (t : ℝ) : HasDerivAt cut (2 * max (t - 1) 0) t := by
  have dl (x : ℝ) (hx : x ≤ 1) : cut x = 0 := by
    simp [cut, max_eq_right (sub_nonpos.mpr hx)]
  have dr (x : ℝ) (hx : 1 ≤ x) : cut x = (x - 1) ^ 2 := by
    simp [cut, max_eq_left (sub_nonneg.mpr hx)]
  have l (h : t ≤ 1) : HasDerivWithinAt cut (2 * max (t - 1) 0) (Iic 1) t := by
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr dl (dl _ h)
  have r (h : 1 ≤ t) : HasDerivWithinAt cut (2 * max (t - 1) 0) (Ici 1) t := by
    rw [max_eq_left (sub_nonneg.mpr h)]
    have d : HasDerivAt (fun z : ℝ => (z - 1) ^ 2) (2 * (t - 1)) t := by
      convert ((hasDerivAt_id' t).sub_const 1).pow 2 using 1
      norm_num
    exact d.hasDerivWithinAt.congr dr (dr _ h)
  rcases lt_trichotomy t 1 with h | h | h
  · exact (l h.le).hasDerivAt (Iic_mem_nhds h)
  · have a := (l h.le).union (r h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at a
  · exact (r h.le).hasDerivAt (Ici_mem_nhds h)

/-- No overshoot of the well, for any restoring force of the indicated sign. -/
theorem barrier {u v g : ℝ → ℝ} {c : ℝ} (u0 : u 0 = 0)
    (du : ∀ x ≥ 0, HasDerivAt u (v x) x) (dv : ∀ x ≥ 0, HasDerivAt v (g x) x)
    (hu : Tendsto u atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 0))
    (sg : ∀ x ≥ 0, 1 < u x → 0 ≤ g x) : ∀ x ≥ 0, u x ≤ 1 := by
  have dc := fun x hx => (cutDeriv (u x)).comp x (du x hx)
  have dp := fun x hx => (dc x hx).mul (dv x hx)
  have hmono := increasing dp (by
    intro x hx
    have a : 0 ≤ cut (u x) * g x := by
      rcases le_or_gt (u x) 1 with h | h
      · simp [cut, max_eq_right (sub_nonpos.mpr h)]
      · exact mul_nonneg (sq_nonneg _) (sg x hx h)
    apply add_nonneg _ a
    rw [mul_assoc, ← sq]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _))
  have lim : Tendsto (fun x => cut (u x) * v x) atTop (𝓝 0) := by
    simpa using (((cutDeriv c).continuousAt.tendsto.comp hu).mul hv)
  have hn (x : ℝ) (hx : 0 ≤ x) : cut (u x) * v x ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hx (hx.trans hy) hy
  have hanti := decreasing dc (by
    intro x hx
    rcases le_or_gt (u x) 1 with h | h
    · simp [max_eq_right (sub_nonpos.mpr h)]
    have pos : 0 < max (u x - 1) 0 := lt_max_of_lt_left (sub_pos.mpr h)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (nonpos_of_mul_nonpos_right (hn x hx) (pow_pos pos 2)))
  intro x hx
  have a : cut (u x) ≤ cut (u 0) := hanti (le_refl 0 : (0 : ℝ) ≤ 0) hx hx
  rw [u0] at a
  by_contra! h
  have pos : 0 < max (u x - 1) 0 := lt_max_of_lt_left (sub_pos.mpr h)
  exact (pow_pos pos 2).not_ge (by simpa [cut] using a)

def force (t B : ℝ) := -(375/64) * t^8 * (1-t^9) / B^2
def potential (t : ℝ) := 1/16 + 15/16 * (1 - (t / (12/5))^9)^2

theorem potentialPos (t : ℝ) : 0 < potential t := by
  unfold potential
  positivity

theorem normalization (u B : ℝ) :
    HasDerivAt potential (-(375/64) * u^8 * (1-u^9) * (12/5) / 2) (12/5 * u) ∧
    2 * (-(375/64) * u^8 * (1-u^9) * (12/5) / 2) / B^2 = (12/5) * force u B := by
  constructor
  · have d := (((((hasDerivAt_id' (12/5 * u)).div_const (12/5)).pow 9).const_sub 1).pow 2)
    convert (d.const_mul (15/16)).const_add (1/16) using 1
    · rfl
    · norm_num [Pi.pow_apply]
      ring
  · unfold force
    ring

structure Orbit where
  u : ℝ → ℝ
  v : ℝ → ℝ
  B : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ
  h : ℝ
  M : ℝ
  hp : 0 < h
  Bp : ∀ x ≥ 0, 0 < B x
  u0 : u 0 = 0
  B0 : B 0 = 1
  b0 : b 0 = M / 2
  constraint : M^2 + (12/5 * v 0)^2 = h^2 + 4
  du : ∀ x ≥ 0, HasDerivAt u (v x) x
  dv : ∀ x ≥ 0, HasDerivAt v (force (u x) (B x)) x
  dB : ∀ x ≥ 0, HasDerivAt B (b x) x
  db : ∀ x ≥ 0, HasDerivAt b ((h^2 - (12/5 * v x)^2) * B x / 4) x
  hu : Tendsto u atTop (𝓝 c)
  hv : Tendsto v atTop (𝓝 0)

theorem range (o : Orbit) : ∀ x ≥ 0, 0 ≤ o.u x ∧ o.u x ≤ 1 ∧
    0 ≤ o.v x ∧ o.v x ≤ o.v 0 ∧ o.u x ≤ o.v 0 * x := by
  have up := barrier o.u0 o.du o.dv o.hu o.hv (by
    intro x _ h
    unfold force
    have k := one_le_pow₀ h.le (n := 9)
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      (sub_nonpos.mpr k)) (sq_nonneg _))
  have anti := decreasing o.dv (by
    intro x hx
    have k : o.u x ^ 9 ≤ 1 := by
      simpa using (Odd.strictMono_pow (by decide : Odd 9)).monotone (up x hx)
    unfold force
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      (sub_nonneg.mpr k)) (sq_nonneg _))
  have vn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ o.v x := by
    apply le_of_tendsto o.hv
    filter_upwards [eventually_ge_atTop x] with y hy
    exact anti hx (hx.trans hy) hy
  have z : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have diff := decreasing (fun t ht => (o.du t ht).sub
    ((hasDerivAt_id' t).const_mul (o.v 0))) (by
      intro t ht
      simpa using anti z ht ht)
  intro x hx
  have lo : o.u 0 ≤ o.u x := increasing o.du vn z hx hx
  rw [o.u0] at lo
  refine ⟨lo,up x hx,vn x hx,anti z hx hx,?_⟩
  simpa [o.u0] using diff z hx hx

theorem comparison (o : Orbit) (hm : 2 ≤ o.M) (x : ℝ) (hx : 0 ≤ x) :
    o.u x / o.B x ≤ o.v 0 := by
  have z : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have mb := increasing o.db (by
    intro t ht
    obtain ⟨_,_,a,b,_⟩ := range o t ht
    have k : (12/5 * o.v t)^2 ≤ (12/5 * o.v 0)^2 := by gcongr
    have q := o.Bp t ht
    exact div_nonneg (mul_nonneg (by nlinarith [o.constraint]) q.le) (by norm_num))
  have lin := increasing (fun t ht => (o.dB t ht).sub (hasDerivAt_id' t)) (by
    intro t ht
    have a : o.b 0 ≤ o.b t := mb z ht ht
    linarith [o.b0])
  have a : o.B 0 - 0 ≤ o.B x - x := lin z hx hx
  obtain ⟨_,_,p,q,r⟩ := range o x hx
  exact (div_le_iff₀ (o.Bp x hx)).mpr (r.trans
    (mul_le_mul_of_nonneg_left (by linarith [o.B0]) (p.trans q)))

def A (t : ℝ) := 2 * (375/64) * (t^7/7 - t^16/16)

theorem dA (t : ℝ) : HasDerivAt A (2 * (375/64) * t^6 * (1-t^9)) t := by
  have d := hasDerivAt_id' t
  convert ((((d.pow 7).div_const 7).sub ((d.pow 16).div_const 16)).const_mul
    (2 * (375/64))) using 1
  · rfl
  · norm_num
    ring

theorem boundedA {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : A t ≤ 3375/3584 := by
  have m : MonotoneOn A (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun x => 2 * (375/64) * x^6 * (1-x^9))
      (fun x _ => (dA x).continuousAt.continuousWithinAt)
      (fun x _ => (dA x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨l,r⟩ := (interior_subset hx : x ∈ Icc (0 : ℝ) 1)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ l r))
  have h := m (show t ∈ Icc 0 1 from ⟨ht,hu⟩) (right_mem_Icc.mpr zero_le_one) hu
  exact h.trans (by norm_num [A])

/-- A monotone quantity with total available gain strictly below the initial
kinetic term. -/
theorem gain (o : Orbit) (hm : 2 ≤ o.M) :
    MonotoneOn (fun x => o.v x ^ 2 + o.v 0 ^ 2 * A (o.u x)) (Ici 0) := by
  let g (x : ℝ) := 2 * (375/64) * o.u x^6 * (1-o.u x^9) * o.v x *
    (o.v 0 ^ 2 - (o.u x / o.B x)^2)
  apply increasing (g := g)
  · intro x hx
    have dp := ((o.dv x hx).pow 2).add
      (((dA (o.u x)).comp x (o.du x hx)).const_mul (o.v 0 ^ 2))
    convert dp using 1
    · rfl
    · unfold g force
      simp only [div_pow]
      ring
  · intro x hx
    obtain ⟨l,r,a,_,_⟩ := range o x hx
    have q := sub_nonneg.mpr (pow_le_one₀ l r (n := 9))
    have k := div_nonneg l (o.Bp x hx).le
    exact mul_nonneg (by positivity : 0 ≤ 2 * (375/64) * o.u x^6 *
      (1-o.u x^9) * o.v x) (sub_nonneg.mpr (pow_le_pow_left₀ k (comparison o hm x hx) 2))

theorem noScalarCharge (o : Orbit) (hm : 2 ≤ o.M) : o.v 0 = 0 := by
  have h : o.v 0 ^ 2 ≤ 0 ^ 2 + o.v 0 ^ 2 * (3375/3584) := by
    apply ge_of_tendsto ((o.hv.pow 2).add_const (o.v 0 ^ 2 * (3375/3584)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    obtain ⟨l,r,_⟩ := range o x hx
    have h := gain o hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
    have hz : A (o.u 0) = 0 := by norm_num [o.u0,A]
    simp only [hz,mul_zero,add_zero] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundedA l r) (sq_nonneg _)))
  nlinarith [sq_nonneg (o.v 0)]

theorem missing (o : Orbit) : o.M ≠ 2 := by
  intro e
  have h := o.constraint
  rw [e,noScalarCharge o e.ge] at h
  nlinarith [o.hp]

theorem chord : Real.sqrt (1 + (1/20)^2 - 2 * (1/20) * Real.cos (6/5)) +
    1/4 * (1/20) < 1 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 6/5)
  apply lt_sub_iff_add_lt.mp
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 - 1/4 * (1/20))]
  linarith

end RotationFloorHole
