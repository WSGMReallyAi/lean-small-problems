module
public import LeanSmallProblems.BlackHoles.SlowRotation

/-!
# Uniqueness for the reduced multi-field slow-rotation boundary value problem

K is a positive diagonal coefficient in the open interval, the potential is a
positive diagonal matrix plus a nonnegative rank-one term in the weighted metric.
No assumption of equal fields or equal weights is required.
-/
@[expose] public section
noncomputable section
namespace SlowRotation
open Set Filter Topology Finset

variable {ι : Type*} [Fintype ι]

def chargeSum (p e : ι → ℝ) (b : ι → ℝ → ℝ) (t : ℝ) :=
  ∑ i, p i * e i * b i t

/-- First-order system for the homogeneous difference of two magnetic profiles.
F is K times the derivative of b. Both boundary fluxes vanish. -/
structure Homogeneous (T : ℝ) (p e : ι → ℝ) (k a : ι → ℝ → ℝ) (w : ℝ → ℝ)
    (u v : ι → ℝ → ℝ) : Prop where
  cu : ∀ i, ContinuousOn (u i) (Icc 0 T)
  cv : ∀ i, ContinuousOn (v i) (Icc 0 T)
  left : ∀ i, v i 0 = 0
  right : ∀ i, v i T = 0
  du : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (u i) (v i t / k i t) t
  dv : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (v i)
    (2 * a i t * u i t + 4 * w t * e i * chargeSum p e u t) t

variable {T : ℝ} {p e : ι → ℝ} {k a : ι → ℝ → ℝ} {w : ℝ → ℝ}
  {u v : ι → ℝ → ℝ}

def pairing (p : ι → ℝ) (u v : ι → ℝ → ℝ) (t : ℝ) := ∑ i, p i * (u i t * v i t)

def energy (p e : ι → ℝ) (k a : ι → ℝ → ℝ) (w : ℝ → ℝ) (u v : ι → ℝ → ℝ) (t : ℝ) :=
  (∑ i, p i * (v i t ^ 2 / k i t + 2 * a i t * u i t ^ 2)) +
    4 * w t * chargeSum p e u t ^ 2

theorem Homogeneous.deriv_pair (H : Homogeneous T p e k a w u v) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pairing p u v) (energy p e k a w u v t) t := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((H.du t ht i).fun_mul (H.dv t ht i)).const_mul (p i)
  convert hd using 1
  · rfl
  unfold energy
  rw [sq (chargeSum _ _ _ _), ← mul_assoc]
  conv => lhs; rhs; rhs; unfold chargeSum
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

structure Positive (T : ℝ) (p : ι → ℝ) (k a : ι → ℝ → ℝ) (w : ℝ → ℝ) : Prop where
  length : 0 < T
  weights : ∀ i, 0 < p i
  kin : ∀ t ∈ Ioo 0 T, ∀ i, 0 < k i t
  pot : ∀ t ∈ Ioo 0 T, ∀ i, 0 < a i t
  coupling : ∀ t ∈ Ioo 0 T, 0 ≤ w t

theorem Homogeneous.trivial (H : Homogeneous T p e k a w u v) (P : Positive T p k a w) :
    ∀ i, EqOn (u i) 0 (Icc 0 T) ∧ EqOn (v i) 0 (Icc 0 T) := by
  have hn (t : ℝ) (ht : t ∈ Ioo 0 T) (i : ι) :
      0 ≤ p i * (v i t ^ 2 / k i t + 2 * a i t * u i t ^ 2) := by
    have := P.weights i
    have := P.kin t ht i
    have := P.pot t ht i
    positivity
  have hc : ContinuousOn (pairing p u v) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((H.cu i).mul (H.cv i))
  have hm : MonotoneOn (pairing p u v) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := energy p e k a w u v)
      (convex_Icc 0 T) hc
    · rw [interior_Icc]
      exact fun t ht => (H.deriv_pair ht).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      unfold energy
      have := P.coupling t ht
      exact add_nonneg (sum_nonneg fun i _ => hn t ht i) (by positivity)
  have he : EqOn (pairing p u v) 0 (Icc 0 T) := by
    intro t ht
    have l := hm (left_mem_Icc.mpr P.length.le) ht ht.1
    have r := hm ht (right_mem_Icc.mpr P.length.le) ht.2
    rw [show pairing p u v 0 = 0 by simp [pairing, H.left]] at l
    rw [show pairing p u v T = 0 by simp [pairing, H.right]] at r
    exact le_antisymm r l
  have hz (t : ℝ) (ht : t ∈ Ioo 0 T) : energy p e k a w u v t = 0 := by
    have heq : pairing p u v =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact he (Ioo_subset_Icc_self hx)
    exact (H.deriv_pair ht).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq heq)
  intro i
  have hzero (t : ℝ) (ht : t ∈ Ioo 0 T) : u i t = 0 ∧ v i t = 0 := by
    have heq := hz t ht
    unfold energy at heq
    have hw := P.coupling t ht
    have hp := P.weights i
    have hk := P.kin t ht i
    have ha := P.pot t ht i
    have hle := single_le_sum (f := fun j =>
      p j * (v j t ^ 2 / k j t + 2 * a j t * u j t ^ 2))
      (fun j _ => hn t ht j) (mem_univ i)
    have hle' := hle.trans (show _ ≤ (0:ℝ) from by
      linarith only [heq, show 0 ≤ 4 * w t * chargeSum p e u t ^ 2 by positivity])
    constructor
    · by_contra h
      have : 0 < p i * (v i t ^ 2 / k i t + 2 * a i t * u i t ^ 2) := by positivity
      exact this.not_ge hle'
    · by_contra h
      have : 0 < p i * (v i t ^ 2 / k i t + 2 * a i t * u i t ^ 2) := by positivity
      exact this.not_ge hle'
  have hsub : Icc 0 T ⊆ closure (Ioo 0 T) := by rw [closure_Ioo P.length.ne]
  have hu : EqOn (u i) 0 (Ioo 0 T) := fun t ht => (hzero t ht).1
  have hv : EqOn (v i) 0 (Ioo 0 T) := fun t ht => (hzero t ht).2
  exact ⟨hu.of_subset_closure (H.cu i) continuousOn_const Ioo_subset_Icc_self hsub,
    hv.of_subset_closure (H.cv i) continuousOn_const Ioo_subset_Icc_self hsub⟩

/-- Magnetic boundary problem with prescribed source. The physical source is
6 w e. Allowing a residual also lets us compare a trial profile with a solution. -/
structure Forced (T : ℝ) (p e : ι → ℝ) (k a : ι → ℝ → ℝ) (w : ℝ → ℝ)
    (u v f : ι → ℝ → ℝ) : Prop where
  cu : ∀ i, ContinuousOn (u i) (Icc 0 T)
  cv : ∀ i, ContinuousOn (v i) (Icc 0 T)
  left : ∀ i, v i 0 = 0
  right : ∀ i, v i T = 0
  du : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (u i) (v i t / k i t) t
  dv : ∀ t ∈ Ioo 0 T, ∀ i, HasDerivAt (v i)
    (2 * a i t * u i t + 4 * w t * e i * chargeSum p e u t - f i t) t

variable {x y f g : ι → ℝ → ℝ}

theorem charge_sub (p e : ι → ℝ) (x u : ι → ℝ → ℝ) (t : ℝ) :
    chargeSum p e (x - u) t = chargeSum p e x t - chargeSum p e u t := by
  simp [chargeSum, mul_sub, sum_sub_distrib]

theorem Forced.sub (X : Forced T p e k a w x y g) (U : Forced T p e k a w u v f) :
    Forced T p e k a w (x - u) (y - v) (g - f) where
  cu i := (X.cu i).sub (U.cu i)
  cv i := (X.cv i).sub (U.cv i)
  left i := by simp [X.left, U.left]
  right i := by simp [X.right, U.right]
  du t ht i := by
    simp only [Pi.sub_apply, sub_div]
    exact (X.du t ht i).sub (U.du t ht i)
  dv t ht i := by
    convert (X.dv t ht i).sub (U.dv t ht i) using 1
    simp only [Pi.sub_apply, charge_sub]
    ring

theorem Forced.unique (X : Forced T p e k a w x y f) (U : Forced T p e k a w u v f)
    (P : Positive T p k a w) :
    ∀ i, EqOn (x i) (u i) (Icc 0 T) ∧ EqOn (y i) (v i) (Icc 0 T) := by
  have H := X.sub U
  rw [sub_self] at H
  have Z : Homogeneous T p e k a w (x - u) (y - v) :=
    ⟨H.cu, H.cv, H.left, H.right, H.du, fun t ht i => by simpa using H.dv t ht i⟩
  intro i
  obtain ⟨h1, h2⟩ := Z.trivial P i
  exact ⟨fun t ht => sub_eq_zero.mp (h1 ht), fun t ht => sub_eq_zero.mp (h2 ht)⟩

theorem Forced.deriv_pair (U : Forced T p e k a w u v f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pairing p u v) (energy p e k a w u v t - pairing p u f t) t := by
  have hd := HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((U.du t ht i).fun_mul (U.dv t ht i)).const_mul (p i)
  convert hd using 1
  · rfl
  unfold energy pairing
  rw [sq (chargeSum _ _ _ _), ← mul_assoc]
  conv => lhs; lhs; rhs; rhs; unfold chargeSum
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem Forced.wronskian (U : Forced T p e k a w u v f) (X : Forced T p e k a w x y g)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pairing p u y - pairing p x v) (pairing p x f t - pairing p u g t) t := by
  have hd := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((U.du t ht i).fun_mul (X.dv t ht i)).const_mul (p i)).sub
    (HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((X.du t ht i).fun_mul (U.dv t ht i)).const_mul (p i))
  convert hd using 1
  · rfl
  let r := 4 * w t * chargeSum p e x t
  let s := 4 * w t * chargeSum p e u t
  have hz : r * chargeSum p e u t - s * chargeSum p e x t = 0 := by unfold r s; ring
  rw [← add_zero (pairing p x f t - _), ← hz]
  unfold pairing chargeSum
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold r s chargeSum; ring

theorem Positive.energy_nonneg (P : Positive T p k a w) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (e : ι → ℝ) (u v : ι → ℝ → ℝ) : 0 ≤ energy p e k a w u v t := by
  unfold energy
  have := P.coupling t ht
  refine add_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
  have := P.weights i
  have := P.kin t ht i
  have := P.pot t ht i
  positivity

private theorem pairing_cont {x y : ι → ℝ → ℝ}
    (hx : ∀ i, ContinuousOn (x i) (Icc 0 T)) (hy : ∀ i, ContinuousOn (y i) (Icc 0 T)) :
    ContinuousOn (pairing p x y) (Icc 0 T) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hx i).mul (hy i))

/-- For the physical source f = 6 w e, D is 3/2 times the difference in
angular velocities. A strictly negative trial residual pairing fixes its sign. -/
theorem Forced.compare (U : Forced T p e k a w u v f) (X : Forced T p e k a w x y g)
    (P : Positive T p k a w) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 T)) (h0 : D 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt D (pairing p (x - u) f t) t)
    (hr : ∀ t ∈ Ioo 0 T, pairing p x (g - f) t < 0) : D T < 0 := by
  let B := pairing p u y - pairing p x v + pairing p (x - u) (y - v) - D
  have H := X.sub U
  have hc : ContinuousOn B (Icc 0 T) :=
    (((pairing_cont U.cu X.cv).sub (pairing_cont X.cu U.cv)).add
      (pairing_cont H.cu H.cv)).sub hD
  have hm : StrictMonoOn B (Icc 0 T) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t =>
      energy p e k a w (x - u) (y - v) t - pairing p x (g - f) t) (convex_Icc 0 T) hc
    · rw [interior_Icc]
      intro t ht
      apply HasDerivAt.hasDerivWithinAt
      convert ((U.wronskian X ht).add (H.deriv_pair ht)).sub (hd t ht) using 1
      unfold pairing
      simp only [Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
      ring
    · rw [interior_Icc]
      exact fun t ht => sub_pos.mpr ((hr t ht).trans_le (P.energy_nonneg ht _ _ _))
  have hn := hm (left_mem_Icc.mpr P.length.le) (right_mem_Icc.mpr P.length.le) P.length
  simpa [B, pairing, U.left, X.left, U.right, X.right, h0] using hn

end SlowRotation
