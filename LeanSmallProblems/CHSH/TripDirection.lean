module
public import LeanSmallProblems.CHSH.TripAnisotropy
public import LeanSmallProblems.CHSH.CenteredGram

/-! # The obstruction is exactly anisotropy, detected in a Gram-preserving frame -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

namespace W

variable {I : Type*} [Fintype I] {μ : I → ℝ} {d : I → Vec}

def Isotropic (μ : I → ℝ) (d : I → Vec) : Prop :=
  ∀ v : Vec, ∑ i, μ i * ⟪v, d i⟫ ^ 2 = ⟪v, v⟫ / 3

def Congruent (d e : I → Vec) : Prop :=
  ∀ i j, ⟪e i, e j⟫ = ⟪d i, d j⟫

theorem equal_energy (L : Law μ d)
    (flat : ∀ e, Congruent d e → drift μ e = 0)
    (e : I → Vec) (he : Congruent d e) :
    ∑ i, μ i * X (e i) ^ 2 = 1 / 3 := by
  have h1 := flat e he
  let f := fun i => vec (X (e i)) (Z (e i)) (Y (e i))
  have hf : Congruent d f := by
    intro i j
    rw [← he i j, dot_vec, dot_vec]
    simp [f, vec, X, Y, Z]
    ring
  have h2 := flat f hf
  have h3 : ∑ i, μ i * (X (e i) ^ 2 + Y (e i) ^ 2 + Z (e i) ^ 2) = 1 := by
    rw [← L.total]
    apply sum_congr rfl
    intro i _
    have h := (he i i).trans (L.unit i)
    rw [dot_vec, ← sq, ← sq, ← sq] at h
    rw [h, mul_one]
  have fy (i) : Y (f i) = Z (e i) := rfl
  have fx (i) : X (f i) = X (e i) := rfl
  simp only [drift, spread, fy, fx, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
    at h1 h2 h3
  linarith only [h1, h2, h3]

/-- The same Gram extension as in the two-readout inverse problem
moves a prescribed direction onto the first coordinate. -/
theorem of_flat (L : Law μ d)
    (flat : ∀ e, Congruent d e → drift μ e = 0) : Isotropic μ d := by
  intro v
  let a := vec 1 0 0
  have ax (x : Vec) : ⟪a, x⟫ = X x := by rw [dot_vec]; simp [a, vec, X, Y, Z]
  have unit : ⟪a, a⟫ = 1 := (ax a).trans rfl
  have gr : ⟪v, v⟫ = ⟪‖v‖ • a, ‖v‖ • a⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, unit, real_inner_self_eq_norm_sq]
    ring
  obtain ⟨U, hU⟩ := Centered.rotate (fun _ : Unit => v)
    (fun _ => ‖v‖ • a) (fun _ _ => gr)
  have eq (i) : ⟪v, d i⟫ = ‖v‖ * X (U (d i)) := by
    rw [← U.inner_map_map v (d i), hU (), real_inner_smul_left, ax]
  have eg := equal_energy L flat (fun i => U (d i)) (fun i j => U.inner_map_map _ _)
  calc
    _ = ‖v‖^2 * (∑ i, μ i * X (U (d i)) ^ 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [eq]
      ring
    _ = _ := by rw [eg, real_inner_self_eq_norm_sq]; ring

theorem Isotropic.polar (h : Isotropic μ d) (v w : Vec) :
    ∑ i, μ i * (⟪v, d i⟫ * ⟪d i, w⟫) = ⟪v, w⟫ / 3 := by
  have e := h (v + w)
  have e' : (∑ i, μ i * ⟪v + w, d i⟫ ^ 2) = (∑ i, μ i * ⟪v, d i⟫ ^ 2) +
      (∑ i, μ i * ⟪w, d i⟫ ^ 2) + 2 * ∑ i, μ i * (⟪v, d i⟫ * ⟪d i, w⟫) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [inner_add_left, real_inner_comm w (d i)]
    ring
  rw [e, h v, h w, inner_add_left, inner_add_right, inner_add_right, real_inner_comm v w] at e'
  linarith only [e']

def design (L : Law μ d) (h : Isotropic μ d) : Tight.Design I where
  μ := μ
  T i j := 3 * ⟪d i, d j⟫
  c := 1 / 3
  pos := L.pos
  total := L.total
  range := by norm_num
  diag i := by rw [L.unit i]; norm_num
  symm i j := by rw [real_inner_comm]
  proj i j := by
    calc
      _ = 9 * ∑ k, μ k * (⟪d i, d k⟫ * ⟪d k, d j⟫) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [h.polar]; ring

end W

end CHSH.Trip
