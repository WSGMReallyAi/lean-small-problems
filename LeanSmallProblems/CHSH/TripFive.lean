module
public import LeanSmallProblems.CHSH.TripEnvelope

/-! # Five fixed changes of axes detect the full traceless second moment -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace

abbrev Axis := Fin 5
abbrev Features := EuclideanSpace ℝ Axis

def turn (x y z : ℝ) := vec ((x + y) / Real.sqrt 2) ((y - x) / Real.sqrt 2) z

def axes (v : Vec) : Axis → Vec :=
  ![v, vec (Y v) (Z v) (X v), turn (X v) (Y v) (Z v), turn (Y v) (Z v) (X v),
    turn (Z v) (X v) (Y v)]

def feature (v : Vec) : Features := WithLp.toLp 2 fun a => spread (axes v a)

theorem feature_eval (v : Vec) (a : Axis) : feature v a = spread (axes v a) := rfl

theorem turn_pair (x y z a b c : ℝ) :
    ⟪turn x y z, turn a b c⟫ = x * a + y * b + z * c := by
  rw [dot_vec]
  change ((x + y) / Real.sqrt 2) * ((a + b) / Real.sqrt 2) +
      ((y - x) / Real.sqrt 2) * ((b - a) / Real.sqrt 2) + z * c = _
  rw [div_mul_div_comm, div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem turn_entry (x y z : ℝ) : spread (turn x y z) = 2 * x * y := by
  change ((x + y) / Real.sqrt 2) ^ 2 - ((y - x) / Real.sqrt 2) ^ 2 = _
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem axes_gram (v u : Vec) (a : Axis) :
    ⟪axes v a, axes u a⟫ = ⟪v, u⟫ := by
  revert a
  simp only [Axis, Fin.forall_fin_succ]
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun i => Fin.elim0 i⟩
  · change ⟪vec (Y v) (Z v) (X v), vec (Y u) (Z u) (X u)⟫ = _
    rw [dot_vec, dot_vec]
    simp [vec, X, Y, Z]
    ring
  · exact (turn_pair _ _ _ _ _ _).trans (dot_vec v u).symm
  · change ⟪turn (Y v) (Z v) (X v), turn (Y u) (Z u) (X u)⟫ = _
    rw [turn_pair, dot_vec]
    ring
  · change ⟪turn (Z v) (X v) (Y v), turn (Z u) (X u) (Y u)⟫ = _
    rw [turn_pair, dot_vec]
    ring

theorem dot_five (x y : Features) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  simp only [PiLp.inner_apply, Axis, Fin.sum_univ_succ, Finset.univ_eq_empty,
    sum_empty, RCLike.inner_apply, conj_trivial]
  change y 0 * x 0 + (y 1 * x 1 + (y 2 * x 2 + (y 3 * x 3 + (y 4 * x 4 + 0)))) = _
  ring

def diff1 (v : Vec) := X v ^ 2 - Y v ^ 2
def diff2 (v : Vec) := Y v ^ 2 - Z v ^ 2

theorem entries (v : Vec) :
    feature v 0 = diff1 v ∧ feature v 1 = diff2 v ∧
    feature v 2 = 2 * X v * Y v ∧ feature v 3 = 2 * Y v * Z v ∧ feature v 4 = 2 * Z v * X v :=
  ⟨rfl, rfl, turn_entry _ _ _, turn_entry _ _ _, turn_entry _ _ _⟩

def coef (x y : Features) :=
  3 * (x 0 * y 0 + x 1 * y 1 + (x 0 + x 1) * (y 0 + y 1))+
  9 / 2 * (x 2 * y 2 + x 3 * y 3 + x 4 * y 4)

theorem coef_id (u v : Vec) :
    9 * ⟪u, v⟫ ^ 2 - 3 * ⟪u, u⟫ * ⟪v, v⟫ = coef (feature u) (feature v) := by
  obtain ⟨a, b, c, d, e⟩ := entries u
  obtain ⟨f, g, h, k, l⟩ := entries v
  rw [coef, a, b, c, d, e, f, g, h, k, l, diff1, diff2, diff1, diff2, dot_vec, dot_vec, dot_vec]
  ring

theorem coef_bounds (x : Features) : 3 * ⟪x, x⟫ ≤ coef x x ∧ coef x x ≤ 9 * ⟪x, x⟫ := by
  rw [dot_five, coef]
  have a := sq_nonneg (x 0 + x 1)
  have b := sq_nonneg (x 0 - x 1)
  constructor <;> linarith only [a, b, sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]

variable {I : Type*} [Fintype I] {μ : I → ℝ} {n : I → Vec}

theorem EV_apply (f : I → Features) (a : Axis) :
    (EV μ f) a = E μ (fun i => f i a) := by
  simp [EV, E, WithLp.ofLp_sum]

theorem coef_mean (μ : I → ℝ) (f : I → Features) :
    EE μ (fun i j => coef (f i) (f j)) = coef (EV μ f) (EV μ f) := by
  simp only [EE, coef, EV_apply, E_add, E_l, E_r]

theorem moment_features (L : Law μ n) :
    hSq μ n = coef (EV μ (feature ∘ n)) (EV μ (feature ∘ n)) := by
  rw [← coef_mean]
  have e (i j : I) : coef (feature (n i)) (feature (n j)) = 9 * ⟪n i, n j⟫ ^ 2 - 3 := by
    rw [← coef_id, L.unit, L.unit, mul_one, mul_one]
  simp only [EE, hSq, Function.comp_apply, e, E_sub, E_l, E_const L]

theorem upper_features (L : Law μ n) : hSq μ n ≤
    9 * ⟪EV μ (feature ∘ n), EV μ (feature ∘ n)⟫ := by
  rw [moment_features L]
  exact (coef_bounds _).2

theorem drift_features (μ : I → ℝ) (n : I → Vec) (a : Axis) :
    drift μ (fun i => axes (n i) a) = (EV μ (feature ∘ n)) a := by
  rw [EV_apply]
  rfl

theorem detector (L : Law μ n) :
    ∃ e, Congruent n e ∧ hSq μ n ≤ 45 * (drift μ e) ^ 2 := by
  let z := EV μ (feature ∘ n)
  obtain ⟨a, _, h⟩ := exists_max_image univ (fun a => z a ^ 2) univ_nonempty
  have le (b : Axis) : z b ^ 2 ≤ z a ^ 2 := h b (mem_univ b)
  have he : ⟪z, z⟫ ≤ 5 * z a ^ 2 := by
    rw [dot_five]
    linarith only [le 0, le 1, le 2, le 3, le 4]
  refine ⟨fun i => axes (n i) a, fun i j => axes_gram _ _ _, ?_⟩
  rw [drift_features]
  unfold z at he
  linarith only [he, upper_features L]

end CHSH.Trip.W
