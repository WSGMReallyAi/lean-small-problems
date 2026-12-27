module
public import LeanSmallProblems.CHSH.CenteredPure

/-! # Real two-dimensional partner states and reconstruction of the Gram matrix -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis Bundle
open scoped RealInnerProductSpace

def pair (h k : ℝ) : Space Bool := WithLp.toLp 2 fun t => if t then h else k

@[simp] theorem high (h k : ℝ) : pair h k true = h := rfl
@[simp] theorem low (h k : ℝ) : pair h k false = k := rfl

theorem dot (v w : Space Bool) : ⟪v, w⟫ = v true * w true + v false * w false := by
  rw [PiLp.inner_apply, Fintype.sum_bool, Real.inner_apply, Real.inner_apply]

structure Tilt (c : ℝ) where
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b
  aa : a ^ 2 = c
  bb : b ^ 2 = 1 - c

namespace Tilt
variable {c : ℝ} (t : Tilt c)

def make (h0 : 0 < c) (h1 : c < 1) : Tilt c :=
  ⟨√c, √(1-c), Real.sqrt_pos.2 h0, Real.sqrt_pos.2 (sub_pos.mpr h1),
    Real.sq_sqrt h0.le, Real.sq_sqrt (sub_nonneg.mpr h1.le)⟩

theorem unit : t.a ^ 2 + t.b ^ 2 = 1 := by rw [t.aa, t.bb]; ring

def plus := pair t.a t.b

theorem normal : ⟪t.plus, t.plus⟫ = 1 := by
  simpa only [dot, plus, high, low, ← sq] using t.unit

def value (v : Space Bool) : Point :=
  point (v true ^ 2 + v false ^ 2)
    (⟪t.plus, v⟫ * v false / t.b)
    (⟪t.plus, v⟫ * v true / t.a)

theorem mass (v : Space Bool) : t.value v m = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot]
  simp only [value, point, sq]

theorem cross (v : Space Bool) :
    v true * v false = t.a * t.b * (t.value v x + t.value v y - t.value v m) := by
  have ha := t.apos
  have hb := t.bpos
  simp only [value, point, dot, plus, high, low]
  field_simp
  linear_combination -v true * v false * t.unit

theorem diag (v : Space Bool) (i : Bool) :
    v i * v i = (if i then t.value v y else t.value v x) -
      (if i then t.b / t.a else t.a / t.b) * (v true * v false) := by
  have ha := t.apos
  have hb := t.bpos
  cases i <;> simp only [value, point, dot, plus, high, low, Bool.false_eq_true,
    ite_false, ite_true] <;> field_simp <;> ring

variable {A : Type*} [Fintype A]

def values (v : Plane A Bool) : Point := ∑ a, t.value (v a)

theorem trace (v : Plane A Bool) : t.values v m = ‖v‖ ^ 2 := by
  rw [values, Finset.sum_apply, Bundle.norm_sq]
  exact sum_congr rfl fun a _ => t.mass _

theorem cross_sum (v : Plane A Bool) :
    ∑ a, v a true * v a false =
      t.a * t.b * (t.values v x + t.values v y - t.values v m) := by
  simp_rw [t.cross (v _)]
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, values, Finset.sum_apply]

theorem gram {v w : Plane A Bool} (h : t.values v = t.values w) (i j : Bool) :
    ⟪col v i, col v j⟫ = ⟪col w i, col w j⟫ := by
  have hcross : ∑ a, v a true * v a false = ∑ a, w a true * w a false := by
    rw [t.cross_sum v, h, t.cross_sum w]
  have hd (b : Bool) : ∑ a, v a b * v a b = ∑ a, w a b * w a b := by
    simp_rw [t.diag (v _) b, t.diag (w _) b, sum_sub_distrib, ← mul_sum, hcross]
    unfold values at h
    split <;> simp only [← Finset.sum_apply] <;> rw [h]
  simp only [col, PiLp.inner_apply, Real.inner_apply]
  cases i <;> cases j
  · exact hd _
  · simpa only [mul_comm] using hcross
  · exact hcross
  exact hd _

end Tilt

end CHSH.Centered
