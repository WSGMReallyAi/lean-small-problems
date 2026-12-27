module
public import LeanSmallProblems.CHSH.TripCurve

/-! # A common mixed-moment certificate behind the three-axis bound -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extra slack off the triangle in which a violation is possible. -/
def extra (m n : ℝ) := max 0 (m + n - 3 / 2)

/-- Only the aggregate mixed moments on all unit vectors enter the proof.
The nonnegative auxiliary number may vary with the vector. -/
structure Certificate (M N : Op H) (δ : ℝ) : Prop where
  left : Bounded M
  right : Bounded N
  defect : 0 ≤ δ
  test : ∀ v : H, ⟪v, v⟫ = 1 → ∃ z : ℝ, 0 ≤ z ∧
    z ^ 2 ≤ ⟪v, M v⟫ * ⟪v, N v⟫ ∧
    ⟪M v, N v⟫ ≤ ⟪v, M v⟫ + ⟪v, N v⟫ - 3 / 2 + z + δ + extra ⟪v, M v⟫ ⟪v, N v⟫ ∧
    ∀ t : ℝ, 0 < t → ⟪t • M v - N v, t • M v - N v⟫ ≤
      3 * (t ^ 2 * ⟪v, M v⟫ + ⟪v, N v⟫ - 2 * t * z)

namespace Certificate

variable {M N : Op H} {δ : ℝ} (C : Certificate M N δ)
include C

theorem terminal :
    ∀ p ∈ closure (joint M N), 3 / 2 - δ ≤ p.1 + p.2 + 4 * Real.sqrt (p.1 * p.2) := by
  change closure (joint M N) ⊆ {p | 3 / 2 - δ ≤ p.1 + p.2 + 4 * Real.sqrt (p.1 * p.2)}
  refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
  rintro p ⟨v, hv, rfl⟩
  obtain ⟨z, hz, hzz, c, -⟩ := C.test v hv
  let d := Real.sqrt (⟪v, M v⟫ * ⟪v, N v⟫)
  have hp := mul_nonneg (C.left.nonneg v) (C.right.nonneg v)
  have zd : z ≤ d := (Real.le_sqrt hz hp).mpr hzz
  have md : -⟪M v, N v⟫ ≤ 3 * d := by
    apply le_of_sq_le_sq _ (by dsimp [d]; positivity)
    have h := real_inner_mul_inner_self_le (M v) (N v)
    have w := mul_le_mul (C.left.square v) (C.right.square v)
      real_inner_self_nonneg (mul_nonneg (by norm_num) (C.left.nonneg v))
    dsimp only [d]
    rw [neg_sq, mul_pow, Real.sq_sqrt hp]
    linarith only [h, w]
  change 3 / 2 - δ ≤ ⟪v, M v⟫ + ⟪v, N v⟫ + 4 * d
  unfold extra at c
  rcases le_total (⟪v, M v⟫ + ⟪v, N v⟫ - 3 / 2) 0 with j|j
  · rw [max_eq_left j] at c
    linarith only [md, c, zd]
  · have : 0 ≤ d := Real.sqrt_nonneg _
    linarith only [this, j, C.defect]

theorem upper (v : H) (hv : ⟪v, v⟫ = 1) {t : ℝ} (ht : 0 < t) :
    ⟪add M N (a t) (b t) v, add M N (t ^ 2 * b t) (a t) v⟫ ≤
      bound t (δ + extra ⟪v, M v⟫ ⟪v, N v⟫) ⟪v, M v⟫ ⟪v, N v⟫ := by
  obtain ⟨z, hz, -, c, r⟩ := C.test v hv
  have h := r t ht
  have e : (t * b t + a t) ^ 2 ≤ 6 * t * a t * b t := by
    unfold a b
    linarith only [show 0 ≤ 3 * t ^ 2 * (t ^ 2 + 4 * t + 1) by positivity]
  have hn : 0 ≤ a t * b t := by unfold a b; positivity
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (M v) (N v)] at h
  simp only [add_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (M v) (N v), bound]
  linarith only [mul_le_mul_of_nonneg_left h hn,
    mul_le_mul_of_nonneg_left c (sq_nonneg (t * b t + a t)),
    mul_le_mul_of_nonneg_right e hz]

theorem minimum {x y : ℝ} (mem : (x, y) ∈ closure (joint M N))
    (hmin : ∀ p ∈ closure (joint M N), loss x y ≤ loss p.1 p.2) :
    floorAt δ ≤ loss x y := by
  have hmem := box C.left C.right mem
  have hx : 0 ≤ x := hmem.1.1
  have hy : 0 ≤ y := hmem.1.2
  rcases (mul_nonneg hx hy).eq_or_lt with h|h
  · have h0 := C.terminal (x, y) mem
    apply le_trans (floor_end C.defect)
    simp only [loss, ← h, Real.sqrt_zero, mul_zero, add_zero] at h0 ⊢
    exact max_le h0 (add_nonneg hx hy)
  have hxp : 0 < x := pos_of_mul_pos_left h hy
  have hyp : 0 < y := pos_of_mul_pos_right h hx
  let t := Real.sqrt (y / x)
  have ht : 0 < t := by dsimp [t]; positivity
  have heq : y = t ^ 2 * x := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hxp.ne']
  have ha : 0 ≤ a t := by unfold a; positivity
  have hb : 0 ≤ b t := by unfold b; positivity
  have hl : 0 ≤ (2 * t) * loss x y := by unfold loss; positivity
  have sat : a t * x + b t * y = (2 * t) * loss x y := by
    rw [heq]
    exact (price_eq hx ht).symm
  have low (p : ℝ × ℝ) (hp : p ∈ closure (joint M N)) :
      (2 * t) * loss x y ≤ a t * p.1 + b t * p.2 := by
    have hp' := (box C.left C.right hp).1
    exact le_trans (mul_le_mul_of_nonneg_left (hmin p hp) (by positivity))
      (price hp'.1 hp'.2)
  have htan := tangent C.left C.right ha hb hl mem sat low (t ^ 2 * b t) (a t)
    (fun p => bound t (δ + extra p.1 p.2) p.1 p.2) (by unfold bound extra; fun_prop)
    (fun v hv => C.upper v hv ht)
  rcases le_total (3 / 2) (x + y) with hj|hj
  · exact le_trans (floor_le C.defect) (hj.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hh : extra x y = 0 := max_eq_left (by linarith)
  dsimp only at htan
  rw [hh, add_zero] at htan
  rw [← sat, heq] at htan
  rw [heq]
  exact contact C.defect hx ht htan

theorem result (v : H) (hv : ⟪v, v⟫ = 1) :
    floorAt δ ≤ loss ⟪v, M v⟫ ⟪v, N v⟫ := by
  have hp : (⟪v, M v⟫, ⟪v, N v⟫) ∈ closure (joint M N) := subset_closure ⟨v, hv, rfl⟩
  obtain ⟨⟨x, y⟩, mem, hmin⟩ := (compact C.left C.right).exists_isMinOn
    ⟨_, hp⟩ (f := fun p => loss p.1 p.2) (by unfold loss; fun_prop)
  exact le_trans (C.minimum mem (fun p h => hmin h)) (hmin hp)

end Certificate

end CHSH.Trip
