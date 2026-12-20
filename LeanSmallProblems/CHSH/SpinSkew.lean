module

public import LeanSmallProblems.CHSH.SpinModulus

/-! # A commuting response from a skew contraction on two copies -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T A : Op H}

structure Skew (T : Op H) : Prop where
  flip : ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫
  bound : ∀ v, ⟪T v, T v⟫ ≤ ⟪v, v⟫

def dial (T : Op H) (a b : ℝ) : Op (D H) where
  toFun v := pair (a • v.fst + b • T v.snd) (-(b • T v.fst) - a • v.snd)
  map_add' := by intros; apply extD <;> simp <;> module
  map_smul' := by intros; apply extD <;> simp <;> module

lemma dial_apply (T : Op H) (a b : ℝ) (v : D H) :
    dial T a b v = pair (a • v.fst + b • T v.snd) (-(b • T v.fst) - a • v.snd) := rfl

lemma dial_comm (h : Function.Commute A T) (a b : ℝ) :
    Function.Commute (lift A) (dial T a b) := by
  intro v
  apply extD <;> simp [dial_apply, lift_apply, h _]

lemma dial_obs (sk : Skew T) {a b : ℝ} (eq : a ^ 2 + b ^ 2 = 1) :
    Observable (dial T a b) := by
  have sym (x y : D H) : ⟪dial T a b x, y⟫ = ⟪x, dial T a b y⟫ := by
    simp only [dot, dial_apply, fst, snd, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, sk.flip]
    ring
  refine ⟨sym, fun v => ?_⟩
  rw [sym]
  simp only [dot, dial_apply, fst, snd, map_add, map_smul, map_sub, map_neg,
    inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right]
  have one (x : H) : -⟪x, T (T x)⟫ ≤ ⟪x, x⟫ := by
    rw [← sk.flip]
    exact sk.bound x
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (one v.fst) (one v.snd)) (sq_nonneg b),
    congrArg (fun t => t * (⟪v.fst, v.fst⟫ + ⟪v.snd, v.snd⟫)) eq]

lemma flip_entry (sk : Skew T) (sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (com : Function.Commute A T) (x y : H) : ⟪A x, T y⟫ = -⟪A y, T x⟫ := by
  rw [sym, com y, ← neg_eq_iff_eq_neg, ← sk.flip, real_inner_comm]

def two (x y : H) := (√2)⁻¹ • pair x y

lemma half : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma two_dot (x y z w : H) : ⟪two x y, two z w⟫ = (⟪x, z⟫ + ⟪y, w⟫) / 2 := by
  rw [two, two, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, half, dot]
  simp only [fst, snd]
  ring

lemma two_lift (A : Op H) (x y : H) : lift A (two x y) = two (A x) (A y) := by
  rw [two, map_smul]
  rfl

lemma dial_entry (sk : Skew T) (sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (com : Function.Commute A T) (x y : H) (a b : ℝ) :
    ⟪lift A (two x y), dial T a b (two x y)⟫ =
    a * ((⟪A x, x⟫ - ⟪A y, y⟫) / 2) + b * ⟪A x, T y⟫ := by
  rw [two_lift, two, two, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, half]
  simp only [dot, dial_apply, fst, snd, inner_add_right, inner_sub_right, inner_neg_right,
    real_inner_smul_right, flip_entry sk sym com y x]
  ring

lemma best_dial (sk : Skew T) (sym : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (com : Function.Commute A T) (x y : H) :
    ∃ S : Op (D H), Observable S ∧
      (∀ U : Op H, Function.Commute U T → Function.Commute (lift U) S) ∧
      ⟪lift A (two x y), S (two x y)⟫ ^ 2 =
      ((⟪A x, x⟫ - ⟪A y, y⟫) / 2) ^ 2 + ⟪A x, T y⟫ ^ 2 := by
  obtain ⟨a, b, r, sum, val, h, k⟩ := Tilt.normal
    ((⟪A x, x⟫ - ⟪A y, y⟫) / 2) ⟪A x, T y⟫
  refine ⟨_, dial_obs sk sum, fun _ hf => dial_comm hf _ _, ?_⟩
  rw [dial_entry sk sym com, ← val, ← h, ← k,
    show a * (r * a) + b * (r * b) = r by linarith [congrArg (fun z => r * z) sum]]

end CHSH.Quantum.Coherent
