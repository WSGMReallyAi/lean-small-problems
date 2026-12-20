module

public import LeanSmallProblems.CHSH.SharedDistance

/-! # A sharp distance witness for one fixed active receiver -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Plane

def score (T : Table) : ℝ :=
  (‖T true true + T false true‖ + ‖T true true - T false true‖) / 2

lemma score_add (T U : Table) : score (T + U) ≤ score T + score U := by
  simp only [score, Pi.add_apply]
  rw [add_add_add_comm, add_sub_add_comm]
  linarith [norm_add_le (T true true + T false true) (U true true + U false true),
    norm_add_le (T true true - T false true) (U true true - U false true)]

lemma score_mul {a : ℝ} (ha : 0 ≤ a) (T : Table) : score (a • T) = a * score T := by
  simp only [score, Pi.smul_apply, ← smul_add, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg ha]
  ring

theorem fixed_bound {T : Table} (h : T ∈ Fixed) : score T ≤ 1 := by
  apply convexHull_min (t := {U | score U ≤ 1}) _ _ h
  · rintro _ ⟨e,u,v,he,hu,_,rfl⟩
    change score _ ≤ 1
    rcases he with rfl|rfl <;>
      simp [score, rows, ← two_smul ℝ] <;> linarith
  · intro U hu V hv a b ha hb hab
    change score U ≤ 1 at hu
    change score V ≤ 1 at hv
    apply (score_add (a • U) (b • V)).trans
    rw [score_mul ha, score_mul hb]
    nlinarith

lemma norm_coord (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq x.re, sq x.im]

lemma score_le {T : Table} {d : ℝ} (h : ∀ i j, ‖T i j‖ ≤ d) :
    score T ≤ √2 * d := by
  let u := T true true
  let v := T false true
  have hu : ‖u‖ ≤ d := h _ _
  have hv : ‖v‖ ≤ d := h _ _
  have hd := (norm_nonneg _).trans hu
  have hp : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simp only [norm_coord, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  change ((‖u+v‖ + ‖u-v‖)/2)^2 ≤ _
  nlinarith only [hp, sq_nonneg (‖u+v‖ - ‖u-v‖),
    pow_le_pow_left₀ (norm_nonneg _) hu 2, pow_le_pow_left₀ (norm_nonneg _) hv 2]

variable {a b : ℝ}

lemma target_score (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 = 1) :
    score (shape (a^2-b^2) (2*a*b) 1) = a + b := by
  let T := shape (a^2-b^2) (2*a*b) 1
  have plus : ‖T true true + T false true‖ = 2*a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_coord]
    simp [T, shape]
    linear_combination (a^2+b^2-1) * h
  have minus : ‖T true true - T false true‖ = 2*b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_coord]
    simp [T, shape]
    linear_combination (a^2+b^2-1) * h
  change score T = _
  rw [score, plus, minus]
  ring

def cost (a b : ℝ) := (a+b-1)/√2

lemma construction (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ T ∈ Fixed, Near (shape (a^2-b^2) (2*a*b) 1) T (cost a b) := by
  let p := (1+a-b)/2
  let q := (1-a+b)/2
  have hp : 0 ≤ p := by unfold p; nlinarith [sq_nonneg a]
  have hq : 0 ≤ q := by unfold q; nlinarith [sq_nonneg b]
  have he : p + q = 1 := by unfold p q; ring
  let U := rows 1 ⟨a,b⟩ ⟨a,-b⟩
  let V := rows (-1) ⟨-b,a⟩ ⟨b,a⟩
  have hu : U ∈ Fixed := by
    apply subset_convexHull ℝ _
    refine ⟨1,⟨a,b⟩,⟨a,-b⟩,.inl rfl,?_,?_,rfl⟩ <;>
      rw [norm_iff zero_le_one] <;> simp <;> nlinarith
  have hv : V ∈ Fixed := by
    apply subset_convexHull ℝ _
    refine ⟨-1,⟨-b,a⟩,⟨b,a⟩,.inr rfl,?_,?_,rfl⟩ <;>
      rw [norm_iff zero_le_one] <;> simp <;> nlinarith
  have hc : 0 ≤ cost a b := div_nonneg (by nlinarith [mul_nonneg ha hb]) (by positivity)
  refine ⟨_,convex_convexHull ℝ _ hu hv hp hq he,fun i j => ?_⟩
  rw [norm_iff hc, cost, div_pow, Real.sq_sqrt (by norm_num)]
  apply le_of_eq
  simp only [shape, U, V, rows, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, p, q] <;>
    first | linear_combination ((a+b-1)^2/2) * h
          | linear_combination (((a-b)^2-1)/2) * h

theorem fixed_distance (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 = 1) :
    IsLeast {d : ℝ | ∃ Q ∈ Fixed, Near (shape (a^2-b^2) (2*a*b) 1) Q d} (cost a b) := by
  refine ⟨construction ha hb h, ?_⟩
  rintro d ⟨Q,hQ,hd⟩
  let T := shape (a^2-b^2) (2*a*b) 1
  have he : score (T-Q) ≤ √2 * d := score_le hd
  have g := score_add (T-Q) Q
  rw [sub_add_cancel, show score T = a+b from target_score ha hb h] at g
  rw [cost, div_le_iff₀ (by positivity)]
  linarith [fixed_bound hQ]

end CHSH.Quantum.Shared.Plane
