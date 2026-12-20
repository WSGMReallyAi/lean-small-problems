module

public import LeanSmallProblems.CHSH.TensorSpin

/-!
# An explicit state on an eight-dimensional real Clifford module and two qubits

In the order 00, 01, 10, 11 of the receiver qubits the unnormalized
Alice amplitudes are 4|000>, |111> - |011>, |110> + |010>, 4|101>.
We compute the two bilinear correlation forms for all settings at once.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

set_option synthInstance.maxSize 4096

abbrev State := D (D Alice)

def axis (p q c d : ℝ) : Axis := WithLp.toLp 2 (p, WithLp.toLp 2 (q, pair c d))

def ket (a b c d e f g h : ℝ) : Alice :=
  pair (pair (pair a b) (pair c d)) (pair (pair e f) (pair g h))

def raw : State := pair
  (pair (ket 4 0 0 0 0 0 0 0) (ket 0 0 0 (-1) 0 0 0 1))
  (pair (ket 0 0 1 0 0 0 1 0) (ket 0 0 0 0 0 4 0 0))

def psi : State := (1/6 : ℝ) • raw

def A : Axis →ₗ[ℝ] Op State := up (up gamma)
def bob (a b : ℝ) : Op State := pauli a b
def charlie (a b : ℝ) : Op State := lift (pauli a b)

lemma cl : Rank.Clifford A := up_clifford (up_clifford clifford)

lemma psi_unit : ⟪psi, psi⟫ = 1 := by
  rw [psi, real_inner_smul_left, real_inner_smul_right]
  simp only [raw, ket, dot, fst, snd]
  norm_num

lemma gamma_apply (p q c d a b e f g h i j : ℝ) :
    gamma (axis p q c d) (ket a b e f g h i j) = ket
      (p*a + q*g + c*i + d*j) (p*b + q*h + d*i - c*j)
      (p*e - q*i + c*g + d*h) (p*f - q*j + d*g - c*h)
      (q*a + c*e + d*f - p*g) (q*b + d*e - c*f - p*h)
      (c*a + d*b - q*e - p*i) (d*a - c*b - q*f - p*j) := by
  simp only [gamma, extend_apply, axis, ket, fst, snd, WithLp.toLp_fst, WithLp.toLp_snd]
  repeat' apply extD
  all_goals simp [scalar]
  all_goals ring

lemma ket_dot (a b c d e f g h i j k l m n p q : ℝ) :
    ⟪ket a b c d e f g h, ket i j k l m n p q⟫ =
      a*i + b*j + c*k + d*l + e*m + f*n + g*p + h*q := by
  simp [ket, WithLp.prod_inner_apply]
  ring

lemma raw_bob (p q c d a b : ℝ) :
    ⟪A (axis p q c d) raw, bob a b raw⟫ = a * (32*p + 4*q) + b * (16*c) := by
  change ⟪lift (lift (gamma (axis p q c d))) raw, pauli a b raw⟫ = _
  rw [dot]
  simp only [raw, lift_apply, pauli_apply, fst, snd, gamma_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right]
  simp only [dot (H := Alice), fst, snd, ket_dot]
  ring

lemma raw_charlie (p q c d a b : ℝ) :
    ⟪A (axis p q c d) raw, charlie a b raw⟫ = a * (32*p - 4*q) + b * (16*d) := by
  change ⟪lift (lift (gamma (axis p q c d))) raw, lift (pauli a b) raw⟫ = _
  rw [dot]
  simp only [raw, lift_apply, pauli_apply, fst, snd, gamma_apply, dot (H := Alice),
    inner_add_right, inner_sub_right, real_inner_smul_right, ket_dot]
  ring

end CHSH.Quantum.Spin
