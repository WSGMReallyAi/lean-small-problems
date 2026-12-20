module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # A comparison current for the nonextremal radial family -/
@[expose] public section
noncomputable section
namespace RotationMassJacobi
open scoped RealInnerProductSpace
open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def current (h y u t : ℝ) (a b q p : V) :=
  y - ⟪q, p⟫ + 2 * u * ⟪a, p⟫ - u ^ 2 * ⟪a, b⟫ - 2 * u * h - 2 / t

def rate (h u r t dt : ℝ) (a b c q p f : V) :=
  1 - (⟪p, p⟫ + ⟪q, f⟫) + (2 * r * ⟪a, p⟫ + 2 * u * (⟪b, p⟫ + ⟪a, f⟫)) -
  (2 * u * r * ⟪a, b⟫ + u ^ 2 * (⟪b, b⟫ + ⟪a, c⟫)) - 2 * r * h + 2 * dt / t ^ 2

theorem derivative {a b q p : ℝ → V} {u t : ℝ → ℝ} {y r dt h : ℝ} {c f : V}
    (ha : HasDerivAt a (b y) y) (hb : HasDerivAt b c y)
    (hq : HasDerivAt q (p y) y) (hp : HasDerivAt p f y)
    (hu : HasDerivAt u r y) (ht : HasDerivAt t dt y) (ht' : 0 < t y) :
    HasDerivAt (fun s => current h s (u s) (t s) (a s) (b s) (q s) (p s))
      (rate h (u y) r (t y) dt (a y) (b y) c (q y) (p y) f) y := by
  have H := (((((hasDerivAt_id' y).sub (hq.inner ℝ hp)).add
    ((hu.const_mul 2).mul (ha.inner ℝ hp))).sub
      ((hu.pow 2).mul (ha.inner ℝ hb))).sub
        ((hu.const_mul 2).mul_const h)).sub
          ((hasDerivAt_const y (2 : ℝ)).div ht ht'.ne')
  convert H using 1
  · rfl
  unfold rate
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem squares (h u r t dt : ℝ) (a b c q p f : V)
    (hs : ⟪q, c⟫ = ⟪a, f⟫) :
    rate h u r t dt a b c q p f =
      (1 + r ^ 2 * ‖a‖ ^ 2 - 2 * r * h + 2 * dt / t ^ 2) -
        ‖p - r • a - u • b‖ ^ 2 - ⟪q - u • a, f - u • c⟫ := by
  unfold rate
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hs]
  rw [real_inner_comm a p, real_inner_comm b p, real_inner_comm a b]
  ring

theorem residual (h t s w : ℝ) (ht : 0 < t) (hs : t ^ 2 + s = h ^ 2 + w)
    (hs' : 0 ≤ s) :
    let r := h / (t ^ 2 + s)
    1 + r ^ 2 * (t ^ 2 + s) - 2 * r * h + 2 * (-w / 2) / t ^ 2 =
      -(w * s) / (t ^ 2 * (t ^ 2 + s)) := by
  dsimp only
  have ht' : 0 < t ^ 2 + s := by positivity
  field_simp
  linear_combination t ^ 2 * hs

theorem nonpos {h u t w s : ℝ} {a b c q p f : V}
    (ht : 0 < t) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (he : ‖a‖ ^ 2 = t ^ 2 + s) (hk : t ^ 2 + s = h ^ 2 + w)
    (hsym : ⟪q, c⟫ = ⟪a, f⟫) (hpos : 0 ≤ ⟪q - u • a, f - u • c⟫) :
    rate h u (h / ‖a‖ ^ 2) t (-w / 2) a b c q p f ≤ 0 := by
  rw [squares _ _ _ _ _ _ _ _ _ _ _ hsym, he, residual h t s w ht hk hs]
  exact sub_nonpos.mpr ((sub_le_self _ (sq_nonneg _)).trans
    ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hw hs))
      (by positivity)).trans hpos))

theorem decreasing {a b c q p f : ℝ → V} {u t w s : ℝ → ℝ} {h : ℝ}
    (ha : ∀ y ≥ 0, HasDerivAt a (b y) y)
    (hb : ∀ y ≥ 0, HasDerivAt b (c y) y)
    (hq : ∀ y ≥ 0, HasDerivAt q (p y) y)
    (hp : ∀ y ≥ 0, HasDerivAt p (f y) y)
    (hu : ∀ y ≥ 0, HasDerivAt u (h / ‖a y‖ ^ 2) y)
    (ht : ∀ y ≥ 0, HasDerivAt t (-w y / 2) y)
    (ht' : ∀ y ≥ 0, 0 < t y) (hw : ∀ y ≥ 0, 0 ≤ w y) (hs : ∀ y ≥ 0, 0 ≤ s y)
    (he : ∀ y ≥ 0, ‖a y‖ ^ 2 = t y ^ 2 + s y)
    (hk : ∀ y ≥ 0, t y ^ 2 + s y = h ^ 2 + w y)
    (hsym : ∀ y ≥ 0, ⟪q y, c y⟫ = ⟪a y, f y⟫)
    (hpos : ∀ y ≥ 0, 0 ≤ ⟪q y - u y • a y, f y - u y • c y⟫) :
    AntitoneOn (fun y => current h y (u y) (t y) (a y) (b y) (q y) (p y)) (Ici 0) := by
  have hd (y : ℝ) (hy : 0 ≤ y) :=
    derivative (h := h) (ha y hy) (hb y hy) (hq y hy) (hp y hy) (hu y hy) (ht y hy) (ht' y hy)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
  intro y hy
  have hy' : 0 ≤ y := interior_subset hy
  rw [(hd y hy').deriv]
  exact nonpos (ht' y hy') (hw y hy') (hs y hy') (he y hy') (hk y hy') (hsym y hy')
    (hpos y hy')

theorem endpoint {F : ℝ → ℝ} {M h d : ℝ} (hM : 0 < M) (hh : 0 < h)
    (hm : AntitoneOn F (Ici 0)) (hz : F 0 = -2 / M)
    (hl : Tendsto F atTop (𝓝 (-2 * d / h))) : h / M ≤ d := by
  have he : -2 * d / h ≤ -2 / M := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    rw [← hz]
    exact hm (mem_Ici.mpr le_rfl) hy hy
  rw [div_le_div_iff₀ hh hM] at he
  rw [div_le_iff₀ hM]
  linarith

end RotationMassJacobi
