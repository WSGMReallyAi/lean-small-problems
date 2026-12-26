module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

/-! # Comparing successive truncations of a scalar potential

See notes/rotation-stair.md for the field equations, existence of the
comparison profile, and the analytic hypotheses of the separation test.
-/
@[expose] public section
noncomputable section
namespace RotationFloorStair
open Set Filter Topology

/-- At every zero before the right endpoint the function crosses upwards. -/
theorem noDown {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn f (Icc a b)) (init : 0 ≤ f a)
    (d : ∀ x ∈ Ico a b, f x = 0 → ∃ v > 0, HasDerivAt f v x) :
    0 ≤ f b := by
  by_contra! neg
  let S := Icc a b ∩ f ⁻¹' Ici 0
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x,⟨⟨ax,xb⟩,px⟩,last⟩ := compact.exists_isGreatest
    ⟨a,⟨left_mem_Icc.mpr ab,init⟩⟩
  change 0 ≤ f x at px
  have lt := xb.lt_of_ne (by rintro rfl; exact neg.not_ge px)
  have zero : f x = 0 := by
    by_contra ne
    obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' xb
      (cont.mono (Icc_subset_Icc ax le_rfl)) (show (0 : ℝ) ∈ Icc (f b) (f x) from ⟨neg.le,px⟩)
    have bound : y ≤ x := last (show y ∈ S from ⟨⟨ax.trans hy.1,hy.2⟩,eq.ge⟩)
    exact ne ((le_antisymm hy.1 bound) ▸ eq)
  obtain ⟨v,hv,dv⟩ := d x ⟨ax,lt⟩ zero
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < b-x ∧
      0 < t⁻¹ * (f (x+t) - f x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr lt)), dv.tendsto_slope_zero_right.eventually
        (lt_mem_nhds hv)] with t ht ht' hs
    exact ⟨ht,ht',hs⟩
  obtain ⟨t,ht,ht',hs⟩ := ev.exists
  have hp := pos_of_mul_pos_right hs (inv_nonneg.mpr ht.le)
  have bound : x+t ≤ x := last (show x+t ∈ S from
    ⟨⟨by linarith,by linarith⟩,show 0 ≤ f (x+t) by linarith⟩)
  linarith

/-- U = 2 B', W is the zero-parameter comparison mass, P and Q the
respective rescaled scalar speeds at the same scalar value. -/
theorem comparison {U W P Q B : ℝ → ℝ} {h b : ℝ}
    (hb : 0 ≤ b) (hh : 0 < h) (init : W 0 ≤ U 0)
    (cont : ContinuousOn (fun x => U x - W x) (Icc 0 b))
    (bp : ∀ x ∈ Ico 0 b, 0 < B x)
    (pp : ∀ x ∈ Ico 0 b, 0 < P x)
    (qp : ∀ x ∈ Ico 0 b, 0 < Q x)
    (shell : ∀ x ∈ Ico 0 b, U x ^ 2 + P x ^ 2 =
      (h * B x) ^ 2 + W x ^ 2 + Q x ^ 2)
    (du : ∀ x ∈ Ico 0 b, HasDerivAt U
      (((h * B x) ^ 2 - P x ^ 2) / (2 * B x)) x)
    (dw : ∀ x ∈ Ico 0 b, HasDerivAt W (-Q x * P x / (2 * B x)) x) :
    W b ≤ U b := by
  refine sub_nonneg.mp (noDown (f := fun x => U x - W x) hb cont (sub_nonneg.mpr init) ?_)
  intro x hx eq
  have k := shell x hx
  rw [sub_eq_zero.mp eq] at k
  have pos := bp x hx
  have v := qp x hx
  have larger : Q x < P x := by
    nlinarith [pp x hx, sq_pos_of_pos (mul_pos hh pos)]
  refine ⟨_,?_,(du x hx).sub (dw x hx)⟩
  rw [← sub_div]
  exact div_pos (by nlinarith [mul_pos v (sub_pos.mpr larger)]) (by positivity)

/-- If the scalar crosses a flat part of width at least 2 at constant
speed v, convexity from the comparison would contradict the shell bound. -/
theorem flatBlock {B b : ℝ → ℝ} {l r v C h : ℝ} (hlr : l ≤ r)
    (bl : 0 < B l) (bp : ∀ x ∈ Icc l r, 0 < B x)
    (vpos : 0 < v) (cp : 0 < C) (init : C ≤ 2 * b l)
    (shell : (2 * b l) ^ 2 + (B l * v) ^ 2 = (h * B l) ^ 2 + C ^ 2)
    (db : ∀ x ∈ Icc l r, HasDerivAt b ((h ^ 2 - v ^ 2) * B x / 4) x)
    (dB : ∀ x ∈ Icc l r, HasDerivAt B (b x) x)
    (width : 2 ≤ v * (r - l)) (stop : B r * v ≤ C) : False := by
  have k : 0 ≤ h ^ 2 - v ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos bl)
    nlinarith only [shell, sq_le_sq' (by linarith : - (2 * b l) ≤ C) init]
  have mb := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (f' := fun x => (h ^ 2 - v ^ 2) * B x / 4)
    (fun x hx => (db x hx).continuousAt.continuousWithinAt)
    (fun x hx => (db x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => div_nonneg (mul_nonneg k (bp x (interior_subset hx)).le) (by norm_num))
  have d := fun x hx => (dB x hx).sub ((hasDerivAt_id' x).const_mul (C/2))
  have lin := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
    (f' := fun x => b x - C/2 * 1)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by
      have hx' := (interior_subset hx : x ∈ Icc l r)
      linarith [mb (left_mem_Icc.mpr hlr) hx' hx'.1])
  have step : B l - C/2*l ≤ B r - C/2*r :=
    lin (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  nlinarith only [mul_le_mul_of_nonneg_right step vpos.le,
    mul_le_mul_of_nonneg_left width cp.le, mul_pos bl vpos,stop]

/-- In the last passage between two critical values of the scalar,
x = signed scalar displacement, v = x', a = x''. -/
theorem separation {x v a : ℝ → ℝ} {L R : ℝ}
    (lp : 0 < L) (rp : 0 < R) (x0 : x 0 = 0) (v0 : 0 < v 0)
    (dx : ∀ t ≥ 0, HasDerivAt x (v t) t) (dv : ∀ t ≥ 0, HasDerivAt v (a t) t)
    (xl : Tendsto x atTop (𝓝 L)) (vl : Tendsto (fun t => (R + t) * v t) atTop (𝓝 0)) :
    ∃ t > 0, 4 * (R + t) ^ 2 * a t ≤ -x t := by
  by_contra! h
  let G := fun t => 2 * (R + t) * v t - x t
  have d := fun t ht => ((((hasDerivAt_id' t).const_add R).const_mul 2).mul
    (dv t ht)).sub (dx t ht)
  have g0 : 0 < G 0 := by simp [G,x0,rp,v0]
  have nn (b : ℝ) (hb : 0 ≤ b) : 0 ≤ G b := by
    refine noDown hb (fun t ht => (d t ht.1).continuousAt.continuousWithinAt) g0.le ?_
    intro t ht eq
    have tp := ht.1.lt_of_ne (by rintro rfl; exact g0.ne eq.symm)
    refine ⟨_,?_,d t ht.1⟩
    apply pos_of_mul_pos_right _ (show 0 ≤ 2 * (R + t) by positivity)
    unfold G at eq
    nlinarith [h t tp]
  have neg : 0 ≤ 2 * (0 : ℝ) - L := by
    apply ge_of_tendsto ((vl.const_mul 2).sub xl)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [G,mul_assoc] using nn t ht
  linarith

/-- Uniform upper bound for the chord trial, with final potential
at most one sixteenth of the initial one. -/
theorem chord {s t : ℝ} (hs : 7 / 25 ≤ s) (ht : t ≤ 1 / 4) :
    Real.sqrt (1 + (1/20) ^ 2 - 2 * (1/20) * s) + t * (1/20) < 1 := by
  apply lt_sub_iff_add_lt.mp
  rw [Real.sqrt_lt' (by linarith : (0 : ℝ) < 1 - t * (1/20))]
  nlinarith [sq_nonneg t]

/-- Absorption for the supremum of the derivative of a regular extremal
scalar, with small local derivative bound K and lower radius bound H. -/
theorem extremalFlat {K H D : ℝ} (hp : 0 < H) (small : K < H ^ 2)
    (dn : 0 ≤ D) (estimate : D ≤ K * D / H ^ 2) : D = 0 := by
  rw [le_div_iff₀ (by positivity)] at estimate
  nlinarith

end RotationFloorStair
