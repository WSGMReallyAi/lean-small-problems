module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Growth from a negative even energy and a positive odd kinetic form -/
@[expose] public section
noncomputable section
namespace RotationSplitGrowth
open Set
open scoped RealInnerProductSpace

variable {Y P A K : ℝ → ℝ} {d : ℝ}

theorem curvature {y p a k : ℝ} (hd : 0 < d) (hy : 0 < y)
    (h : a = 4 * k + 2 * d) (hc : p ^ 2 ≤ 4 * y * k) :
    2 * d * y ≤ a * y - p ^ 2 ∧ 0 < a * y - p ^ 2 := by
  constructor
  · nlinarith
  · nlinarith [mul_pos hd hy]

theorem positive (hd : 0 < d) (hp : P 0 = 0)
    (hP : ∀ t ≥ 0, HasDerivAt P (A t) t)
    (he : ∀ t ≥ 0, A t = 4 * K t + 2 * d) (hk : ∀ t ≥ 0, 0 ≤ K t)
    {t : ℝ} (ht : 0 < t) : 0 < P t := by
  have hm : StrictMonoOn P (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x hx => (hP x hx).continuousAt.continuousWithinAt)
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    rw [(hP x h).deriv, he x h]
    linarith [hk x h]
  simpa [hp] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht

theorem increasing (hy : 0 < Y 0) (hp : P 0 = 0)
    (hY : ∀ t ≥ 0, HasDerivAt Y (P t) t)
    (h : ∀ t > 0, 0 < P t) {t : ℝ} (ht : 0 ≤ t) : 0 < Y t := by
  have hm : MonotoneOn Y (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hY x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hY x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hg : 0 ≤ x := interior_subset hx
    rw [(hY x hg).deriv]
    rcases hg.eq_or_lt with e | e
    · simp [← e, hp]
    · exact (h x e).le
  exact hy.trans_le (hm le_rfl ht ht)

theorem ratio (hd : 0 < d) (hy : ∀ t ≥ 0, 0 < Y t)
    (hY : ∀ t ≥ 0, HasDerivAt Y (P t) t)
    (hP : ∀ t ≥ 0, HasDerivAt P (A t) t)
    (he : ∀ t ≥ 0, A t = 4 * K t + 2 * d)
    (hc : ∀ t ≥ 0, P t ^ 2 ≤ 4 * Y t * K t) :
    MonotoneOn (fun t => P t / Y t) (Ici 0) := by
  have H (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun t => P t / Y t)
      ((A t * Y t - P t ^ 2) / Y t ^ 2) t := by
    rw [pow_two]
    exact (hP t ht).div (hY t ht) (hy t ht).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (H x hx).continuousAt.continuousWithinAt)
    (fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have g : 0 ≤ x := interior_subset hx
  rw [(H x g).deriv]
  exact div_nonneg (curvature hd (hy x g) (he x g) (hc x g)).2.le (sq_nonneg _)

theorem exponential {T r t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t)
    (hY : ∀ x ≥ 0, HasDerivAt Y (P x) x)
    (hr : ∀ x ≥ T, r * Y x ≤ P x) :
    Y T * Real.exp (r * (t - T)) ≤ Y t := by
  let F := fun x => Y x / Real.exp (r * (x - T))
  have h (x : ℝ) (hx : T ≤ x) : HasDerivAt F
      ((P x * Real.exp (r * (x - T)) - Y x * (Real.exp (r * (x - T)) * (r * 1))) /
        Real.exp (r * (x - T)) ^ 2) x :=
    (hY x (hT.trans hx)).div ((((hasDerivAt_id' x).sub_const T).const_mul r).exp)
      (Real.exp_pos _).ne'
  have hm : MonotoneOn F (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have g : T ≤ x := interior_subset hx
    rw [(h x g).deriv]
    apply div_nonneg _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right (hr x g) (Real.exp_pos (r * (x - T))).le]
  have hle := hm (show T ∈ Ici T from le_rfl) ht ht
  rw [← le_div_iff₀ (Real.exp_pos _)]
  simpa [F] using hle

theorem growth (hd : 0 < d) (hy : 0 < Y 0) (hp : P 0 = 0)
    (hY : ∀ t ≥ 0, HasDerivAt Y (P t) t)
    (hP : ∀ t ≥ 0, HasDerivAt P (A t) t)
    (he : ∀ t ≥ 0, A t = 4 * K t + 2 * d) (hk : ∀ t ≥ 0, 0 ≤ K t)
    (hc : ∀ t ≥ 0, P t ^ 2 ≤ 4 * Y t * K t) {T : ℝ} (hT : 0 < T) :
    ∃ r > 0, ∀ t ≥ T, r ^ 2 * Y T * Real.exp (r * (t - T)) ≤ 4 * K t := by
  have pp : ∀ t > 0, 0 < P t := fun _ ht => positive hd hp hP he hk ht
  have yy : ∀ t ≥ 0, 0 < Y t := fun _ ht => increasing hy hp hY pp ht
  let r := P T / Y T
  have pr : 0 < r := div_pos (pp T hT) (yy T hT.le)
  have hr : ∀ t ≥ T, r * Y t ≤ P t := fun t ht =>
    (le_div_iff₀ (yy t (hT.le.trans ht))).mp (ratio hd yy hY hP he hc hT.le (hT.le.trans ht) ht)
  refine ⟨r, pr, fun t ht => ?_⟩
  have g := hT.le.trans ht
  have hs := pow_le_pow_left₀ (mul_pos pr (yy t g)).le (hr t ht) 2
  have hb : r ^ 2 * Y t ≤ 4 * K t := by
    apply le_of_mul_le_mul_right _ (yy t g)
    nlinarith only [hs, hc t g]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (exponential hT.le ht hY hr) (sq_nonneg r)).trans hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w p a : ℝ → E}

theorem virial {t : ℝ} (hw : HasDerivAt w (p t) t) (hp : HasDerivAt p (a t) t)
    (he : ⟪w t, a t⟫ = ‖p t‖ ^ 2 + d) :
    HasDerivAt (fun x => ‖w x‖ ^ 2) (2 * ⟪w t, p t⟫) t ∧
    HasDerivAt (fun x => 2 * ⟪w x, p x⟫) (4 * ‖p t‖ ^ 2 + 2 * d) t := by
  constructor
  · simp_rw [← real_inner_self_eq_norm_sq]
    convert hw.inner ℝ hw using 1
    rw [real_inner_comm (p t)]
    ring
  · convert ((hw.inner ℝ hp).const_mul 2) using 1
    rw [he, real_inner_self_eq_norm_sq]
    ring

theorem kinetic (hd : 0 < d) (hw0 : w 0 ≠ 0) (hp0 : p 0 = 0)
    (hw : ∀ t ≥ 0, HasDerivAt w (p t) t) (hp : ∀ t ≥ 0, HasDerivAt p (a t) t)
    (he : ∀ t ≥ 0, ⟪w t, a t⟫ = ‖p t‖ ^ 2 + d) {T : ℝ} (hT : 0 < T) :
    ∃ r > 0, ∀ t ≥ T, r ^ 2 * ‖w T‖ ^ 2 * Real.exp (r * (t - T)) ≤ 4 * ‖p t‖ ^ 2 := by
  refine growth (Y := fun x => ‖w x‖ ^ 2) (P := fun x => 2 * ⟪w x, p x⟫)
    (A := fun x => 4 * ‖p x‖ ^ 2 + 2 * d) (K := fun x => ‖p x‖ ^ 2) hd
    (pow_pos (norm_pos_iff.mpr hw0) 2) (by simp [hp0])
    (fun t ht => (virial (hw t ht) (hp t ht) (he t ht)).1)
    (fun t ht => (virial (hw t ht) (hp t ht) (he t ht)).2)
    (fun _ _ => rfl) (fun _ _ => sq_nonneg _) ?_ hT
  intro t _
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (w t) (p t)) 2
  rw [sq_abs] at h
  nlinarith only [h]

end RotationSplitGrowth
