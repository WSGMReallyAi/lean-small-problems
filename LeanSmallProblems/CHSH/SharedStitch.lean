module
public import LeanSmallProblems.CHSH.SharedBatch

/-! # Sampling and disturbance bounds for overlapping lists

The empirical quadratic operators are represented by real linear maps.
The form used for the product estimate can have a kernel.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Stitch
open Spin Reverse

section Sampling
variable {H I S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma scaled_young (u z : H) {h : ℝ} (hh : 0 < h) :
    ⟪u, z⟫ ≤ h / 4 * ‖u‖ ^ 2 + ‖z‖ ^ 2 / h := by
  have p : 0 ≤ ⟪h • u - (2 : ℝ) • z, h • u - (2 : ℝ) • z⟫ :=
    real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm z u] at p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at p
  rw [real_inner_comm z u]
  field_simp
  linarith

/-- A first-order condition for the population minimizer, against one
sample-dependent competitor. No independence from that competitor is used. -/
lemma sample_step (A B : Op H) (w v : H) {h : ℝ} (hh : 0 < h)
    (opt : ⟪A w, w⟫ ≤ ⟪A w, v⟫)
    (sym : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (pos : ∀ x, 0 ≤ ⟪B x, x⟫) :
    ⟪B w, w⟫ / 2 ≤ ⟪B v, v⟫ / 2 + h / 4 * ‖A w - B w‖ ^ 2 +
      ‖v - w‖ ^ 2 / h := by
  have p := pos (w - v)
  have q := scaled_young (A w - B w) (v - w) hh
  simp only [map_sub, inner_sub_left, inner_sub_right] at p q
  linarith [sym v w, real_inner_comm v (B w)]

/-- Averaging the one-sample inequality. The hypotheses on the empirical
mean and its variance are stated only at the population minimizer. -/
theorem sampled [Fintype S] (A : Op H) (B : S → Op H) (w : H) (v : S → H)
    (p : S → ℝ) {h e d : ℝ} (hh : 0 < h)
    (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (opt : ∀ i, ⟪A w, w⟫ ≤ ⟪A w, v i⟫)
    (sym : ∀ i x y, ⟪B i x, y⟫ = ⟪x, B i y⟫)
    (pos : ∀ i x, 0 ≤ ⟪B i x, x⟫)
    (emp : ∀ i, ⟪B i (v i), v i⟫ ≤ e)
    (diam : ∀ i, ‖v i - w‖ ^ 2 ≤ d)
    (mean : ∑ i, p i * ⟪B i w, w⟫ = ⟪A w, w⟫)
    (variance : h * ∑ i, p i * ‖A w - B i w‖ ^ 2 ≤ ⟪A w, w⟫) :
    ⟪A w, w⟫ ≤ 2 * e + 4 * d / h := by
  have r (i : S) : p i * ⟪B i w, w⟫ ≤
      p i * (e + 2 * d / h) + h / 2 * (p i * ‖A w - B i w‖ ^ 2) := by
    have q := sample_step A (B i) w (v i) hh (opt i) (sym i) (pos i)
    have t : ⟪B i w, w⟫ ≤ e + 2 * d / h + h / 2 * ‖A w - B i w‖ ^ 2 := by
      rw [mul_div_assoc]
      linarith [emp i, div_le_div_of_nonneg_right (diam i) hh.le]
    exact (mul_le_mul_of_nonneg_left t (hp i)).trans_eq (by ring)
  have s := sum_le_sum (s := univ) fun i _ => r i
  rw [mean, sum_add_distrib, ← sum_mul, one, ← mul_sum] at s
  rw [mul_div_assoc] at s ⊢
  linarith

lemma centered [Fintype I] (p : I → ℝ) (x : I → H) (y : H)
    (one : ∑ i, p i = 1) (hy : ∑ i, p i • x i = y) :
    ∑ i, p i * ‖x i - y‖ ^ 2 ≤ ∑ i, p i * ‖x i‖ ^ 2 := by
  have ip : ∑ i, p i * ⟪x i, y⟫ = ‖y‖ ^ 2 := by
    simp only [← real_inner_smul_left, ← sum_inner, hy, real_inner_self_eq_norm_sq]
  simp only [norm_sub_sq_real, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  simp_rw [show ∀ i, p i * (2 * ⟪x i, y⟫) = 2 * (p i * ⟪x i, y⟫) from fun i => by ring]
  rw [← mul_sum, ip, ← sum_mul, one]
  nlinarith [sq_nonneg ‖y‖]

/-- Second moment of a sum of centered, uncorrelated vectors. -/
theorem secondMoment [Fintype I] [Fintype S] (p : S → ℝ) (x : I → S → H)
    {r : ℝ} (diag : ∀ i, ∑ s, p s * ‖x i s‖ ^ 2 ≤ r)
    (cross : ∀ i j, i ≠ j → ∑ s, p s * ⟪x i s, x j s⟫ = 0) :
    ∑ s, p s * ‖∑ i, x i s‖ ^ 2 ≤ Fintype.card I * r := by
  classical
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s := univ) (g := fun _ => r) ?_).trans_eq (by simp)
  intro i hi
  rw [sum_comm, sum_eq_single i]
  · simp only [real_inner_self_eq_norm_sq]
    exact diag i
  · exact fun j _ h => cross j i h
  · simp
end Sampling

/-- One outcome of the Hellinger comparison for a residual functional.
Here r is the square root of the reserved mass fraction. -/
lemma residual {x y u v s t r : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (su : s ≤ u) (tv : t ≤ v) (ux : r * u ≤ x) (vy : r * v ≤ y)
    (ex : x ^ 2 = u ^ 2 - s ^ 2) (ey : y ^ 2 = v ^ 2 - t ^ 2) :
    r ^ 2 * (x - y) ^ 2 ≤ 2 * ((u - v) ^ 2 + (s - t) ^ 2) := by
  by_cases h : 0 < x + y
  · have e : r * |x - y| ≤ |u - v| + |s - t| := by
      apply le_of_mul_le_mul_right _ h
      calc
        _ = r * |(u-v)*(u+v) - (s-t)*(s+t)| := by
          rw [mul_assoc, ← abs_of_pos h, ← abs_mul]
          congr 2
          nlinarith
        _ ≤ r * (|(u-v)*(u+v)| + |(s-t)*(s+t)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hr
        _ = |u-v| * (r * (u+v)) + |s-t| * (r * (s+t)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ u+v by linarith),
            abs_of_nonneg (add_nonneg hs ht)]
          ring
        _ ≤ _ := by
          rw [add_mul]
          have a : r * (s+t) ≤ r * (u+v) := by gcongr
          gcongr <;> linarith
    have z := pow_le_pow_left₀ (mul_nonneg hr (abs_nonneg (x-y))) e 2
    rw [mul_pow, sq_abs] at z
    nlinarith [sq_nonneg (|u-v| - |s-t|), sq_abs (u-v), sq_abs (s-t)]
  · rw [show x - y = 0 by linarith]
    nlinarith [sq_nonneg (u-v), sq_nonneg (s-t)]


variable {H I : Type*} [AddCommGroup H] [Module ℝ H]
/-- Real symmetric form on observables. No nondegeneracy is required. -/
structure Form (H : Type*) [AddCommGroup H] [Module ℝ H] where
  q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  sym : ∀ x y, q x y = q y x
  pos : ∀ x, 0 ≤ q x x

namespace Form
variable (F : Form H)
structure Step (T : (H →ₗ[ℝ] H)) : Prop where
  sym : ∀ x y, F.q (T x) y = F.q x (T y)
  low : ∀ x, F.q (T x) (T x) ≤ F.q x (T x)
  high : ∀ x, F.q x (T x) ≤ F.q x x

/-- Positivity in the form and bounded orbits imply both step inequalities.
The proof uses discrete convexity and works before quotienting by the kernel. -/
theorem of_bounded (T : H →ₗ[ℝ] H)
    (sym : ∀ x y, F.q (T x) y = F.q x (T y))
    (positive : ∀ x, 0 ≤ F.q x (T x))
    (bounded : ∀ x, ∃ M : ℝ, ∀ n : ℕ, F.q (T^[n] x) (T^[n] x) ≤ M) :
    F.Step T := by
  have inc (x : H) : F.q (T x) (T x) - F.q x x ≤
      F.q (T (T x)) (T (T x)) - F.q (T x) (T x) := by
    have p := F.pos (x - T (T x))
    simp only [map_sub, LinearMap.sub_apply] at p
    linarith [sym (T x) x, sym x (T x)]
  have dec (x : H) : F.q (T x) (T x) ≤ F.q x x := by
    let d := F.q (T x) (T x) - F.q x x
    have lin (n : ℕ) : F.q x x + n * d ≤ F.q (T^[n] x) (T^[n] x) ∧
        d ≤ F.q (T (T^[n] x)) (T (T^[n] x)) - F.q (T^[n] x) (T^[n] x) := by
      induction n with
      | zero => simp [d]
      | succ n ih =>
        rw [Function.iterate_succ_apply', Nat.cast_succ]
        exact ⟨by linarith [ih.1, ih.2], ih.2.trans (inc _)⟩
    by_contra! h
    have hd : 0 < d := sub_pos.mpr h
    obtain ⟨M, hM⟩ := bounded x
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - F.q x x) / d)
    linarith [(div_lt_iff₀ hd).mp hn, (lin n).1, hM n]
  have high (x : H) : F.q x (T x) ≤ F.q x x := by
    have p := F.pos (x - T x)
    simp only [map_sub, LinearMap.sub_apply] at p
    linarith [sym x x, dec x]
  refine ⟨sym, ?_, high⟩
  intro x
  have p := positive (x - T x)
  simp only [map_sub, LinearMap.sub_apply] at p
  linarith [sym x (T x), high (T x)]

lemma drop {T : (H →ₗ[ℝ] H)} (a : F.Step T) (v x : H) :
    4 * F.q v x - F.q x x ≤
      4 * F.q v (T x) - F.q (T x) (T x) + 4 * (F.q v v - F.q v (T v)) := by
  have g := a.high (x - (2 : ℝ) • v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at g
  linarith [a.low x, F.sym x v, a.sym v x, F.sym x (T v)]

def chain (T : I → (H →ₗ[ℝ] H)) : List I → (H →ₗ[ℝ] H)
  | [] => LinearMap.id
  | i :: l => (chain T l).comp (T i)

def cost (T : I → (H →ₗ[ℝ] H)) (v : H) (l : List I) : ℝ :=
  (l.map fun i => F.q v v - F.q v (T i v)).sum

/-- Union bound for a product, not requiring the steps to commute. -/
theorem product (T : I → (H →ₗ[ℝ] H)) (a : ∀ i, F.Step (T i)) (v : H) (l : List I) :
    2 * F.q v v - 2 * F.q v (chain T l v) ≤ 4 * F.cost T v l := by
  have aux (x : H) (w : List I) :
      4 * F.q v x - F.q x x ≤ 4 * F.q v (chain T w x) -
        F.q (chain T w x) (chain T w x) + 4 * F.cost T v w := by
    induction w generalizing x with
    | nil => simp [chain, cost]
    | cons i w ih =>
      simp only [chain, LinearMap.comp_apply, cost, List.map_cons, List.sum_cons]
      have g := ih (T i x)
      unfold cost at g
      linarith [F.drop (a i) v x]
  have z := F.pos (v - chain T l v)
  simp only [map_sub, LinearMap.sub_apply] at z
  linarith [aux v l, F.sym v (chain T l v)]
end Form
end CHSH.Quantum.Shared.Stitch
