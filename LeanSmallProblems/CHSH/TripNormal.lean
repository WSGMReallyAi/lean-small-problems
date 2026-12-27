module
public import LeanSmallProblems.CHSH.TripQuadrupole

/-! # Both score functions in one physical state, with an identical second-order term -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W.Coherent

open scoped RealInnerProductSpace
open CHSH.Quantum Spin
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

theorem norm_pos (h : 0 < S u v) (k : Features) : 0 < normSq u v k :=
  add_pos_of_pos_of_nonneg (by positivity) (power_range k).1

def state (u v : ℝ) (k : Features) := (Real.sqrt (normSq u v k))⁻¹ • ket u v k

theorem unit (h : 0 < S u v) (k : Features) : ⟪state u v k, state u v k⟫ = 1 := by
  rw [state, real_inner_smul_left, real_inner_smul_right, ket_norm, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (norm_pos h k).le, inv_mul_cancel₀ (norm_pos h k).ne']

def play (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) : Game Space n where
  A i := ref (n i)
  B i := bob (n i)
  C i := carol (n i)
  pair i j := pair_law (hn i) (hn j)
  state := state u v k
  unit := unit h k

theorem play_left (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) (i : I) :
    let G := play hn h k
    normSq u v k * G.left G.state i =
      2 * v * (u + v) + 2 * u * ⟪k, feature (n i)⟫ + second k (n i) := by
  change normSq u v k * ⟪state u v k, ref (n i) (bob (n i) (state u v k))⟫ = _
  rw [← (pair_law (hn i) (hn i)).ha.symm, state, map_smul, map_smul,
    real_inner_smul_left, real_inner_smul_right, ket_left, hn i, mul_one, evaluate,
    ← mul_assoc (Real.sqrt _)⁻¹, ← sq, inv_pow, Real.sq_sqrt (norm_pos h k).le,
    mul_inv_cancel_left₀ (norm_pos h k).ne']

theorem play_right (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) (i : I) :
    let G := play hn h k
    normSq u v k * G.right G.state i =
      2 * u * (u + v) + 2 * v * ⟪k, feature (n i)⟫ + second k (n i) := by
  change normSq u v k * ⟪state u v k, ref (n i) (carol (n i) (state u v k))⟫ = _
  rw [← (pair_law (hn i) (hn i)).ha.symm, state, map_smul, map_smul,
    real_inner_smul_left, real_inner_smul_right, ket_right, hn i, mul_one, evaluate,
    ← mul_assoc (Real.sqrt _)⁻¹, ← sq, inv_pow, Real.sq_sqrt (norm_pos h k).le,
    mul_inv_cancel_left₀ (norm_pos h k).ne']

theorem difference (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) (i : I) :
    let G := play hn h k
    normSq u v k * (G.left G.state i - G.right G.state i) =
      2 * (v - u) * (u + v - ⟪k, feature (n i)⟫) := by
  dsimp only
  rw [mul_sub, play_left hn h k i, play_right hn h k i]
  ring

def Single (n : I → Vec) (u v : ℝ) (d : I → ℝ) :=
  ∃ (hn : ∀ i, ⟪n i, n i⟫ = 1) (h : 0 < S u v) (k : Features) (s : ℝ),
    0 < s ∧ Meets u v s d (play hn h k)

end CHSH.Trip.W.Coherent
