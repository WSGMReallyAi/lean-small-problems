module
public import LeanSmallProblems.CHSH.CenteredLift

/-! # Projective measurement and merging of hidden refinements -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
namespace Bundle

variable {A T R J : Type*} [Fintype A] [Fintype T] [Fintype R] [DecidableEq R]
  (lab : A → R)

def keep (r : R) : Plane A T →ₗ[ℝ] Plane A T :=
  act fun a => if lab a = r then LinearMap.id else 0

omit [Fintype A] [Fintype R] in
theorem keep_apply (r : R) (v : Plane A T) (a : A) :
    keep lab r v a = if lab a = r then v a else 0 := by
  simp only [keep, act_apply]
  split <;> rfl

def measure (U : Rotation A) (r : R) : Plane A T →ₗ[ℝ] Plane A T :=
  (lift U.symm).comp ((keep lab r).comp (lift U))

omit [Fintype R] in
theorem measure_apply (U : Rotation A) (r : R) (v : Plane A T) :
    measure lab U r v = lift U.symm (keep lab r (lift U v)) := rfl

omit [Fintype R] in
theorem measure_idem (U : Rotation A) (r : R) (v : Plane A T) :
    measure lab U r (measure lab U r v) = measure lab U r v := by
  simp only [measure_apply, show ∀ w : Plane A T, lift U (lift U.symm w) = w from
    fun w => cancel U.symm w]
  congr 1
  apply PiLp.ext
  intro a
  simp only [keep_apply]
  split <;> rfl

omit [Fintype R] in
theorem measure_symm (U : Rotation A) (r : R) (v w : Plane A T) :
    ⟪measure lab U r v, w⟫ = ⟪v, measure lab U r w⟫ := by
  have h (s : Plane A T) : lift U (lift U.symm s) = s := cancel U.symm s
  rw [← preserve U, ← preserve U v, measure_apply, measure_apply, h, h,
    PiLp.inner_apply, PiLp.inner_apply]
  apply sum_congr rfl
  intro a _
  simp only [keep_apply]
  split <;> simp

theorem measure_sum (U : Rotation A) (v w : Plane A T) :
    ∑ r, ⟪measure lab U r v, measure lab U r w⟫ = ⟪v, w⟫ := by
  simp only [measure_apply, preserve U.symm]
  rw [← preserve U v w]
  simp only [PiLp.inner_apply (keep lab _ _) (keep lab _ _)]
  rw [sum_comm, PiLp.inner_apply]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (lab a)]
  · simp only [keep_apply, ite_true]
  · intro b _ hb
    simp [keep_apply, Ne.symm hb]
  simp

omit [Fintype R] in
theorem measure_comm (U : Rotation A) (r : R)
    (L : Space T →ₗ[ℝ] Space T) (v : Plane A T) :
    measure lab U r (act (fun _ => L) v) = act (fun _ => L) (measure lab U r v) := by
  have h (s : Plane A T) : keep lab r (act (fun _ => L) s) =
      act (fun _ => L) (keep lab r s) := by
    apply PiLp.ext
    intro a
    simp only [keep_apply, act_apply]
    split <;> simp
  rw [measure_apply, lift_comm, h, lift_comm, measure_apply]

variable [Fintype J]

omit [Fintype R] [DecidableEq R] in
theorem read_lift (B : Probe J (Space T)) (U : Rotation A) (v : Plane A T) :
    (direct (fun _ => B)).read (lift U v) = (direct (fun _ => B)).read v := by
  ext <;> simp only [Probe.read, direct, ← real_inner_self_eq_norm_sq, ← lift_comm,
    preserve]

omit [Fintype R] in
theorem read_measure (B : Probe J (Space T)) (U : Rotation A) (r : R) (v : Plane A T) :
    (direct (fun _ => B)).read (measure lab U r v) =
      Column.whole (fun a => if lab a = r then B.read (lift U v a) else Column.zero J) := by
  rw [measure_apply, read_lift, direct_read]
  congr 1
  funext a
  rw [keep_apply]
  split
  · rfl
  ext <;> simp [Probe.read, Column.zero]

end Bundle

end CHSH.Centered
