module
public import LeanSmallProblems.BlackHoles.RotationModes
public import LeanSmallProblems.BlackHoles.RotationResidual
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Completeness of angular moments and reduction of injectivity to radial
boundary identities. Induction in the monomial degree replaces a spherical
harmonic series and never differentiates an infinite sum. -/
@[expose] public section
noncomputable section
namespace RotationMoments
open Set MeasureTheory RotationModes RotationResidual RotationConvergence

def moment (f : ℝ → ℝ) (n : ℕ) := ∫ y in (-1 : ℝ)..1, f y * y ^ n

theorem determinate {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hm : ∀ n, moment f n = 0) : EqOn f 0 (Icc (-1) 1) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hi (p : Polynomial ℝ) :
      IntervalIntegrable (fun x => f x * p.eval x) volume (-1) 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le (hf.mul p.continuous.continuousOn)
  have hp (p : Polynomial ℝ) : (∫ x in (-1 : ℝ)..1, f x * p.eval x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q h1 h2 =>
      simp only [Polynomial.eval_add, mul_add, intervalIntegral.integral_add (hi p) (hi q), h1, h2,
        add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_left_comm (f _) a,
        intervalIntegral.integral_const_mul]
      exact mul_eq_zero_of_right a (hm n)
  intro y hy
  change f y = 0
  by_contra h
  let I := ∫ x in (-1 : ℝ)..1, f x ^ 2
  have hI : 0 < I := intervalIntegral.integral_pos hab (hf.pow 2)
    (fun x _ => sq_nonneg _) ⟨y, hy, sq_pos_of_ne_zero h⟩
  let ε := min 1 (I / 4)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p, hnear⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf ε hε
  have hu : I ≤ ∫ x in (-1 : ℝ)..1, 2 * (f x * p.eval x) + ε ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le
      (ContinuousOn.intervalIntegrable_of_Icc hab.le (hf.pow 2))
      (((hi p).const_mul 2).add intervalIntegrable_const) ?_
    intro x hx
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hnear x hx).le 2
    rw [sq_abs] at ht
    nlinarith [sq_nonneg (p.eval x)]
  rw [intervalIntegral.integral_add ((hi p).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hp, intervalIntegral.integral_const, smul_eq_mul] at hu
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ I / 4 := min_le_right _ _
  nlinarith

/-- The S factors belong to the integration weights of the angular operator.
The shifts are 0 for v, 1 for c,b, and 2 for d. -/
def mode (j n : ℕ) (f : ℝ → ℝ → ℝ) (r : ℝ) :=
  moment (fun y => (1 - y ^ 2) ^ j * f r y) (n - j) /
    (if j = 0 then 1 else if j = 1 then (n : ℝ) + 1 else (n + 1 : ℝ) * (n + 2 : ℝ))

theorem recover {f : ℝ → ℝ → ℝ} {r : ℝ} (j : ℕ)
    (hf : ContinuousOn (f r) (Icc (-1) 1))
    (hm : ∀ n, j ≤ n → mode j n f r = 0) : EqOn (f r) 0 (Icc (-1) 1) := by
  have hM : EqOn (fun y => (1 - y ^ 2) ^ j * f r y) 0 (Icc (-1) 1) := by
    apply determinate (ContinuousOn.mul (by fun_prop) hf)
    intro n
    have hh := hm (n + j) (by omega)
    unfold mode at hh
    rw [Nat.add_sub_cancel, div_eq_zero_iff] at hh
    exact hh.resolve_right (by split_ifs <;> positivity)
  have he : EqOn (f r) 0 (Ioo (-1) 1) := by
    intro x hx
    have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact (mul_eq_zero.mp (hM (Ioo_subset_Icc_self hx))).resolve_left (by positivity)
  exact he.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])

abbrev Field := ℝ → ℝ → ℝ

structure Fields (ι : Type*) where
  v : ι → Field
  c : ι → Field
  b : ι → Field
  d : Field

structure Background (ι : Type*) where
  h : ℝ
  e : ι → ℝ
  p : ι → ℝ
  Δ : ℝ → ℝ
  a : ι → ℝ → ℝ
  m : ι → ℝ → ℝ
  g : ℝ → ℝ
  hp : ∀ i, 0 < p i
  hw : ∀ r, h < r → 0 < Δ r ∧ 0 < g r ∧ ∀ i, 0 < m i r
  ha : ∀ r, h < r → ∀ i, 0 < a i r ∧ a i r * e i ^ 2 < 1

variable {ι : Type*} [Fintype ι]

def freq (n : ℕ) : ℝ := n * (n + 1 : ℝ)

def ZeroAt (H : Background ι) (F : Fields ι) (n : ℕ) : Prop :=
  ∀ r, H.h < r → (∀ i, mode 0 n (F.v i) r = 0) ∧
    (1 ≤ n → ∀ i, mode 1 n (F.c i) r = 0 ∧ mode 1 n (F.b i) r = 0) ∧
    (2 ≤ n → mode 2 n F.d r = 0)

def MonoEq (H : Background ι) (i : ι) (u : ℝ → ℝ) : Prop :=
  ∃ U : ℝ → ℝ, (∀ r, H.h < r → HasDerivAt u (U r / H.Δ r) r) ∧
    (∀ r, H.h < r → HasDerivAt U (2 * H.a i r * H.e i ^ 2 * u r) r) ∧
    Ends H.h (fun r => u r * U r) ∧ Filter.Tendsto u Filter.atTop (nhds 0)

def EvenEq (H : Background ι) (i : ι) (k : ℝ) (u c : ℝ → ℝ) : Prop :=
  ∃ U C : ℝ → ℝ, (∀ r, H.h < r → HasDerivAt u (U r / H.Δ r) r) ∧
    (∀ r, H.h < r → HasDerivAt c (C r / (H.Δ r * H.a i r)) r) ∧
    (∀ r, H.h < r → HasDerivAt U
      ((k + 2 * H.a i r * H.e i ^ 2) * u r + 4 * H.a i r * H.e i * k * c r) r) ∧
    (∀ r, H.h < r → HasDerivAt C (H.a i r * (k * c r + H.e i * u r)) r) ∧
    Ends H.h (fun r => u r * U r + 4 * k * (c r * C r))

def OddEq (H : Background ι) (k : ℝ) (b : ι → ℝ → ℝ) (d : ℝ → ℝ) : Prop :=
  ∃ (B : ι → ℝ → ℝ) (D : ℝ → ℝ),
    (∀ r, H.h < r → ∀ i, HasDerivAt (b i) (B i r / (H.Δ r * H.m i r)) r) ∧
    (∀ r, H.h < r → ∀ i, HasDerivAt (B i)
      (k * H.m i r * b i r + H.g r * H.e i * twist H.p H.e k b d r) r) ∧
    (∀ r, H.h < r → HasDerivAt d (D r / (H.Δ r * H.g r)) r) ∧
    (∀ r, H.h < r → HasDerivAt (fun s => (k - 2) * D s)
      ((k - 2) * H.g r * twist H.p H.e k b d r) r) ∧
    Ends H.h (fun r => (∑ i, 4 * H.p i * (b i r * B i r)) + d r * ((k - 2) * D r))

/-- The integration-by-parts input. Only lower moments are assumed zero;
the moment at the current degree is determined by the differential equations. -/
structure Projected (H : Background ι) (F : Fields ι) : Prop where
  cont : ∀ r, H.h < r →
    (∀ i, ContinuousOn (F.v i r) (Icc (-1) 1) ∧ ContinuousOn (F.c i r) (Icc (-1) 1) ∧
      ContinuousOn (F.b i r) (Icc (-1) 1)) ∧ ContinuousOn (F.d r) (Icc (-1) 1)
  base : ∀ i, MonoEq H i (mode 0 0 (F.v i))
  step : ∀ n, 1 ≤ n → (∀ j, j < n → ZeroAt H F j) →
    (∀ i, EvenEq H i (freq n) (mode 0 n (F.v i)) (mode 1 n (F.c i))) ∧
      OddEq H (freq n) (fun i => mode 1 n (F.b i)) (if n = 1 then 0 else mode 2 n F.d)

variable {H : Background ι} {F : Fields ι}

theorem Projected.zero_at (h : Projected H F) (n : ℕ) : ZeroAt H F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    by_cases hn : n = 0
    · subst n
      refine ⟨fun i => ?_, by omega, by omega⟩
      obtain ⟨U, du, dU, hend, ht⟩ := h.base i
      exact monopole (Δ := H.Δ) (a := fun s => 2 * H.a i s * H.e i ^ 2)
        (fun s hs => ⟨(H.hw s hs).1, by have := (H.ha s hs i).1; positivity⟩)
        du dU hend ht r hr
    obtain ⟨he, B, D, db, dB, dd, dD, hb⟩ := h.step n (by omega) ih
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hk : 2 ≤ freq n := by unfold freq; nlinarith
    have hev (i : ι) : mode 0 n (F.v i) r = 0 ∧ mode 1 n (F.c i) r = 0 := by
      obtain ⟨U, C, du, dc, dU, dC, hend⟩ := he i
      exact even_mode (e := H.e i) (Δ := H.Δ) (a := H.a i) hk
        (fun s hs => ⟨(H.hw s hs).1, H.ha s hs i⟩) du dc dU dC hend r hr
    obtain ⟨hz, hd⟩ := odd_mode hk H.hp H.hw db dB dd dD hb r hr
    refine ⟨fun i => (hev i).1, fun _ i => ⟨(hev i).2, hz i⟩, fun h2 => ?_⟩
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have ht : 0 < freq n - 2 := by unfold freq; nlinarith
    rw [ite_eq_right (by omega : n ≠ 1)] at hd
    exact (mul_eq_zero.mp hd).resolve_left ht.ne'

def Vanishes (H : Background ι) (F : Fields ι) :=
  ∀ r, H.h < r → (∀ i, EqOn (F.v i r) 0 (Icc (-1) 1) ∧
    EqOn (F.c i r) 0 (Icc (-1) 1) ∧ EqOn (F.b i r) 0 (Icc (-1) 1)) ∧
    EqOn (F.d r) 0 (Icc (-1) 1)

theorem Projected.vanishes (h : Projected H F) : Vanishes H F := by
  intro r hr
  obtain ⟨hi, hd⟩ := h.cont r hr
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact recover 0 (hi i).1 fun n _ => (h.zero_at n r hr).1 i
  · exact recover 1 (hi i).2.1 fun n hn => ((h.zero_at n r hr).2.1 hn i).1
  · exact recover 1 (hi i).2.2 fun n hn => ((h.zero_at n r hr).2.1 hn i).2
  · exact recover 2 hd fun n hn => (h.zero_at n r hr).2.2 hn

/-- Main theorem for a realization of the reduced PDE. The analytic inputs are
a triangular comparison isomorphism, compact remainder, faithful profile values
and the projected radial equations with endpoint data. -/
theorem convergence {Z A : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (D : Model Z A ι) (H : Background ι) (fields : Z → Fields ι)
    (T : Z ≃L[ℝ] Target A ι) (hc : IsCompactOperator (fun z => T z - linear D z))
    (faithful : ∀ z, D.spin z = 0 → Vanishes H (fields z) → z = 0)
    (project : ∀ z, linear D z = 0 → Projected H (fields z)) :
    Converges (residual D) (unitSpin A ι) := by
  apply RotationResidual.convergence D T hc
  intro z hz
  exact faithful z (congrArg Prod.fst hz) (project z hz).vanishes

end RotationMoments
