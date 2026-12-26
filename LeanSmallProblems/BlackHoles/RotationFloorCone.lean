module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Tactic

/-! # Exit directions in finite scalar dimension

The non-nullity of the sphere inclusion (Brouwer) and the analytic exit
and pairing estimates are explicit inputs. See notes/rotation-cone.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCone
open ContinuousMap Topology
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]

abbrev Punct (E : Type) [Zero E] := {x : E // x ≠ 0}

/-- The two nonzero vector families have positive pairing, so the segment
between them misses zero. -/
theorem aligned (f g : C(X, Punct E))
    (hp : ∀ x, 0 < inner ℝ (f x).val (g x).val) : f.Homotopic g := by
  let F : unitInterval × X → E := fun p =>
    (1 - (p.1 : ℝ)) • (f p.2).val + (p.1 : ℝ) • (g p.2).val
  have nz (p : unitInterval × X) : F p ≠ 0 := by
    intro eq
    have ht := p.1.property
    have h := hp p.2
    have k : 0 < ‖(g p.2).val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (g p.2).property)
    have e := congrArg (fun z => inner ℝ z (g p.2).val) eq
    simp only [F,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      inner_zero_left] at e
    rcases ht.2.eq_or_lt with r | r
    · rw [r] at e
      linarith
    · nlinarith only [e,mul_pos (sub_pos.mpr r) h,mul_nonneg ht.1 k.le]
  have cf : Continuous F := by unfold F; fun_prop
  refine ⟨⟨⟨fun p => ⟨F p,nz p⟩,cf.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change F (0,x) = _
    simp [F]
  · intro x
    apply Subtype.ext
    change F (1,x) = _
    simp [F]

/-- Contract a moving comparison field through its domain, a ball
centered at zero. Only its nonvanishing on the swept region is used. -/
theorem contractField (T : C(X, E)) (G : C(E, E))
    (nz : ∀ t : unitInterval, ∀ x, G ((t : ℝ) • T x) ≠ 0)
    (base : G 0 ≠ 0) (g : C(X, Punct E))
    (hg : ∀ x, (g x).val = G (T x)) :
    (ContinuousMap.const X (⟨G 0,base⟩ : Punct E)).Homotopic g := by
  let F : unitInterval × X → E := fun p => G ((p.1 : ℝ) • T p.2)
  have cf : Continuous F := by unfold F; fun_prop
  refine ⟨⟨⟨fun p => ⟨F p,nz p.1 p.2⟩,cf.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    change F (0,x) = G 0
    simp [F]
  · intro x
    apply Subtype.ext
    change F (1,x) = (g x).val
    simp [F,hg]

/-- If the whole annulus exits then its two boundary maps are homotopic.
The lower map cannot point along a contractible family. -/
theorem forceSurvival {survives : Prop} (inc f g : C(X, Punct E)) (c : Punct E)
    (essential : ¬ inc.Homotopic (ContinuousMap.const X c))
    (sweep : ¬ survives → inc.Homotopic f)
    (align : ∀ x, 0 < inner ℝ (f x).val (g x).val)
    (shrink : (ContinuousMap.const X c).Homotopic g) : survives := by
  by_contra miss
  exact essential (((sweep miss).trans (aligned f g align)).trans shrink.symm)

/-- The integrated inequality in an exit direction. -/
theorem positiveExit {V S G g : E} {a M h : ℝ} (unit : ‖g‖ = 1)
    (margin : ‖S‖ < a * (M - h))
    (gain : inner ℝ S g + a * (M - h) ≤ inner ℝ V G) :
    0 < inner ℝ V G := by
  have b := real_inner_le_norm (-S) g
  rw [inner_neg_left,norm_neg,unit,mul_one] at b
  linarith

theorem radiusDensity {v t h : ℝ} (hh : 0 ≤ h) (ht : h < t) :
    v ≤ ((t ^ 2 - h ^ 2 + v ^ 2) / 2) / Real.sqrt (t ^ 2 - h ^ 2) := by
  have p : 0 < t ^ 2 - h ^ 2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  nlinarith [Real.sq_sqrt p.le,sq_nonneg (v - Real.sqrt (t ^ 2 - h ^ 2))]

theorem margin {s a M h C : ℝ} (ha : 0 < a) (hm : h < M)
    (shell : s ^ 2 + M ^ 2 = h ^ 2 + C ^ 2)
    (bound : C ^ 2 < M ^ 2 - h ^ 2 + a ^ 2 * (M - h) ^ 2) :
    s < a * (M - h) := by
  have p := mul_pos ha (sub_pos.mpr hm)
  nlinarith [show (a * (M - h)) ^ 2 = a ^ 2 * (M - h) ^ 2 by ring]

theorem lengthDerivative {t : ℝ → ℝ} {h v y : ℝ} (hh : 0 < h) (ht : h < t y)
    (dt : HasDerivAt t (-((t y ^ 2 - h ^ 2 + v ^ 2) / 2)) y) :
    ∃ r ≥ v, HasDerivAt (fun s => -Real.arcosh (t s / h)) r y := by
  have p : 0 < t y ^ 2 - h ^ 2 := by nlinarith
  have d := (Real.hasDerivAt_arcosh ((lt_div_iff₀ hh).mpr (by simpa using ht) :
    (1 : ℝ) < t y / h)).comp y (dt.div_const h)
  refine ⟨_,?_,d.neg⟩
  have e : (t y / h) ^ 2 - 1 = (t y ^ 2 - h ^ 2) / h ^ 2 := by field_simp
  simp only [e, Real.sqrt_div p.le,Real.sqrt_sq hh.le]
  apply (radiusDensity hh.le ht).trans
  exact le_of_eq (by field_simp)

/-- G = e + A T with skew A. Under a constant logarithmic slope the
projected scalar velocity plus a t is conserved. -/
theorem screwDerivative {T V : ℝ → E} {t : ℝ → ℝ} {e W : E} {a y l : ℝ}
    (A : E →L[ℝ] E) (skew : ∀ v, inner ℝ v (A v) = 0)
    (hT : HasDerivAt T (V y) y) (hV : HasDerivAt V (l • W) y)
    (ht : HasDerivAt t (-l) y) (slope : inner ℝ W (e + A (T y)) = a) :
    HasDerivAt (fun x => inner ℝ (V x) (e + A (T x)) + a * t x) 0 y := by
  have hg := (A.hasFDerivAt.comp_hasDerivAt y hT).const_add e
  have hp := (HasDerivAt.inner ℝ hV hg).add (ht.const_mul a)
  rw [skew,real_inner_smul_left,Function.comp_apply,slope] at hp
  ring_nf at hp
  exact hp

/-- Weak escape obstruction after integration on selected unit windows.
J is the weighted velocity pairing, D the energy with its growth factor. -/
theorem excludeLevel {J D : ℕ → ℝ} {a K : ℝ}
    (p : 0 < a) (j : Filter.Tendsto J Filter.atTop (𝓝 0))
    (d : Filter.Tendsto D Filter.atTop (𝓝 0))
    (bound : ∀ n, a ≤ K * (J n + D n)) : False := by
  have h := ge_of_tendsto ((j.add d).const_mul K) (Filter.Eventually.of_forall bound)
  simp only [add_zero,mul_zero] at h
  exact p.not_ge h

/-- Pointwise estimate underlying the radius-dependent angular test.
W is the logarithmic gradient and l = -t'. -/
theorem fieldDerivative {T V : ℝ → E} {G : E → E} {D : E →L[ℝ] E}
    {W : E} {a y l : ℝ} (hT : HasDerivAt T (V y) y)
    (hV : HasDerivAt V (l • W) y) (hg : HasFDerivAt G D (T y))
    (diss : 0 ≤ inner ℝ (V y) (D (V y))) (pos : 0 ≤ l)
    (slope : a ≤ inner ℝ W (G (T y))) :
    ∃ b ≥ l * a, HasDerivAt (fun s => inner ℝ (V s) (G (T s))) b y := by
  refine ⟨_,?_,HasDerivAt.inner ℝ hV (hg.comp_hasDerivAt y hT)⟩
  rw [real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left slope pos]

/-- A unit-window estimate that allows quadratic loss in the derivative
of the vector field and linear growth of the vector field itself. -/
theorem driftLower {p u a K R V g : ℝ}
    (flow : u * p / 2 + 2 * g - K * R * V ≤ a) {A : ℝ}
    (slope : A - K * V ≤ g) :
    2 * A ≤ a - u * p / 2 + K * (R + 2) * V := by
  linarith

end RotationFloorCone
