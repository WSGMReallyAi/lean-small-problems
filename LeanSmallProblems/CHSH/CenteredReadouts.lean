module
public import LeanSmallProblems.CHSH.CenteredIntervals
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Physical necessity from common projective readouts, including realifications -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace

/-- Projective readouts on a common real inner product space. No relation between
the two readouts is imposed. -/
structure Probe (J H : Type*) [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  P : H →ₗ[ℝ] H
  Q : J → H →ₗ[ℝ] H
  idem : ∀ v, P (P v) = P v
  symm : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫
  idemQ : ∀ j v, Q j (Q j v) = Q j v
  symmQ : ∀ j v w, ⟪Q j v, w⟫ = ⟪v, Q j w⟫
  total : ∀ v, ∑ j, Q j v = v

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Probe
variable (B : Probe J H)

def read (v : H) : Column J :=
  ⟨‖B.P v‖ ^ 2, fun j => ‖B.Q j v‖ ^ 2, fun j => ⟪B.Q j v, B.Q j (B.P v)⟫⟩

theorem cross (v w : H) : ∑ j, ⟪B.Q j v, B.Q j w⟫ = ⟪v, w⟫ := by
  simp only [B.symmQ, B.idemQ, ← inner_sum, B.total]

theorem squares (v : H) : ∑ j, ‖B.Q j v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using B.cross v v

theorem mass (v : H) : (B.read v).mass = ‖v‖ ^ 2 := B.squares v

theorem expect (v : H) : ⟪v, B.P v⟫ = ‖B.P v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, B.symm, B.idem]

theorem read_valid (v : H) : (B.read v).Valid := by
  refine ⟨fun j => sq_nonneg _, (B.cross v (B.P v)).trans (B.expect v),
    fun j => ‖B.Q j (B.P v)‖ ^ 2, fun _ => sq_nonneg _, B.squares _, fun j => ?_⟩
  simpa only [read, real_inner_self_eq_norm_sq, sq] using
    real_inner_mul_inner_self_le (B.Q j v) (B.Q j (B.P v))

theorem total_defect (v : H) (r : J → ℝ) :
    ∑ j, ‖B.Q j (B.P v) - r j • B.Q j v‖ ^ 2 =
      (B.read v).u - 2 * (∑ j, r j * (B.read v).z j) +
        ∑ j, (r j) ^ 2 * (B.read v).w j := by
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, sum_add_distrib, sum_sub_distrib, B.squares, ← mul_sum, read]
  simp_rw [real_inner_comm (B.Q _ v) (B.Q _ (B.P v))]

end Probe

/-- On Alice's side one may take the positive square roots of her effects.
Only the isometry identity for the whole instrument and commutation with the
partner readouts are used. -/
structure Strategy (J H X : Type*) (A : X → Type*) [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [∀ x, Fintype (A x)] where
  B : Probe J H
  state : H
  unit : ‖state‖ ^ 2 = 1
  op : ∀ x, A x → H →ₗ[ℝ] H
  complete : ∀ x v w, ∑ a, ⟪op x a v, op x a w⟫ = ⟪v, w⟫
  commP : ∀ x a v, op x a (B.P v) = B.P (op x a v)
  commQ : ∀ x a j v, op x a (B.Q j v) = B.Q j (op x a v)

namespace Strategy

variable {X : Type*} {A : X → Type*} [∀ x, Fintype (A x)] (S : Strategy J H X A)

def col (x : X) (a : A x) : Column J := S.B.read (S.op x a S.state)

theorem valid (x : X) (a : A x) : (S.col x a).Valid := S.B.read_valid _

theorem norm_id (x : X) (v : H) : ∑ a, ‖S.op x a v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using S.complete x v v

theorem mass (x : X) : ∑ a, (S.col x a).mass = 1 := by
  simp only [col, S.B.mass, S.norm_id, S.unit]

theorem common (x : X) : Column.whole (S.col x) = S.B.read S.state := by
  ext
  · simp only [Column.whole, col, Probe.read, ← S.commP, S.norm_id]
  · simp only [Column.whole, col, Probe.read, ← S.commQ, S.norm_id]
  · simp only [Column.whole, col, Probe.read, ← S.commP, ← S.commQ, S.complete]

theorem pin [DecidableEq J] (x : X) (U : Finset J) :
    (profile (S.col x) U - profile (S.col x) Uᶜ) ^ 2 ≤
      -profile (S.col x) U - profile (S.col x) Uᶜ :=
  normalized_pin (S.valid x) (S.mass x) U

end Strategy

end CHSH.Centered
