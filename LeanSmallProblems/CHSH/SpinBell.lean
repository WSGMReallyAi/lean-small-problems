module

public import LeanSmallProblems.CHSH.TensorSpin

/-!
# A maximally correlated Clifford pair in every finite direction dimension

Each new direction adds one real qubit at each end. The two Clifford
families agree on the distinguished vector and commute on the whole space.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Module
namespace CHSH.Quantum.Spin

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Bell (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : E →ₗ[ℝ] Op H
  C : E →ₗ[ℝ] Op H
  w : H
  ha : Rank.Clifford A
  hc : Rank.Clifford C
  ac : ∀ x y, Function.Commute (A x) (C y)
  unit : ⟪w, w⟫ = 1
  same : ∀ x, C x w = A x w
  mean : ∀ x, ⟪A x w, w⟫ = 0

def Bell.step (s : Bell E H) : Bell (Next E) (D (D H)) where
  A := extend (up s.A)
  C := up (extend s.C)
  w := (√2)⁻¹ • pair (pair s.w 0) (pair 0 s.w)
  ha := extend_clifford (up_clifford s.ha)
  hc := up_clifford (extend_clifford s.hc)
  ac := by
    have act (x : E) (v : D H) : up s.A x v = pair (s.A x v.fst) (s.A x v.snd) := rfl
    have act' (x : Next E) (v : D (D H)) :
        up (extend s.C) x v = pair (extend s.C x v.fst) (extend s.C x v.snd) := rfl
    intro x y v
    apply extD <;> apply extD <;>
      simp [act', extend_apply, act, s.ac x.snd y.snd _] <;> module
  unit := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num)]
    simp only [dot, fst, snd, inner_zero_left, s.unit]
    norm_num
  same := by
    intro x
    rw [map_smul, map_smul]
    apply congrArg
    change lift (extend s.C x) _ = _
    apply extD <;> apply extD <;> simp [lift_apply, extend_apply, up, s.same]
  mean := by
    intro x
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    simp only [dot, extend_apply, fst, snd, inner_add_left, inner_sub_left,
      real_inner_smul_left, inner_zero_right, up, LinearMap.coe_mk, AddHom.coe_mk,
      lift_apply, map_zero, inner_zero_left]
    ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Bell.pull (s : Bell E H) (f : V →ₗᵢ[ℝ] E) : Bell V H where
  A := s.A.comp f.toLinearMap
  C := s.C.comp f.toLinearMap
  w := s.w
  ha := ⟨fun x => s.ha.sym (f x), fun x y z => by
    rw [← f.inner_map_map]; exact s.ha.anti (f x) (f y) z⟩
  hc := ⟨fun x => s.hc.sym (f x), fun x y z => by
    rw [← f.inner_map_map]; exact s.hc.anti (f x) (f y) z⟩
  ac := fun x y => s.ac (f x) (f y)
  unit := s.unit
  same := fun x => s.same (f x)
  mean := fun x => s.mean (f x)

def iso [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (e : finrank ℝ E = finrank ℝ V) :
    E ≃ₗᵢ[ℝ] V :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr e)).repr.trans
    (stdOrthonormalBasis ℝ V).repr.symm

def Bell.empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Subsingleton E] : Bell E ℝ where
  A := 0
  C := 0
  w := 1
  ha := ⟨fun x v w => by simp, fun x y z => by simp [Subsingleton.elim x 0]⟩
  hc := ⟨fun x v w => by simp, fun x y z => by simp [Subsingleton.elim x 0]⟩
  ac := fun x y v => by simp
  unit := by simp
  same := fun _ => rfl
  mean := fun _ => by simp

def HasBell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : FiniteDimensional ℝ H), Nonempty (Bell E H)

lemma dim_next [FiniteDimensional ℝ E] :
    finrank ℝ (Next E) = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, Module.finrank_self, add_comm]

lemma standard (d : ℕ) : HasBell (EuclideanSpace ℝ (Fin d)) := by
  induction d with
  | zero =>
    let _ : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      (Module.finrank_zero_iff (R := ℝ)).mp (by simp)
    exact ⟨ℝ, inferInstance, inferInstance, inferInstance, ⟨Bell.empty _⟩⟩
  | succ d ih =>
    obtain ⟨H, g, sp, fd, ⟨s⟩⟩ := ih
    have e : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) =
        finrank ℝ (Next (EuclideanSpace ℝ (Fin d))) := by rw [dim_next]; simp
    exact ⟨D (D H), inferInstance, inferInstance, inferInstance,
      ⟨s.step.pull (iso e).toLinearIsometry⟩⟩

theorem hasBell (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : HasBell E := by
  obtain ⟨H, g, sp, fd, ⟨s⟩⟩ := standard (finrank ℝ E)
  exact ⟨H, g, sp, fd, ⟨s.pull (stdOrthonormalBasis ℝ E).repr.toLinearIsometry⟩⟩

end CHSH.Quantum.Spin
