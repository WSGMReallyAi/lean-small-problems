module

public import LeanSmallProblems.CHSH.Volume
public import Mathlib.Tactic.Module

/-!
# The four-volume term in a two-receiver spin Hamiltonian

In the +1 sector of (ZX) ⊗ (ZX), a real rotation of the receiver basis
puts the scalar part off the diagonal. This file works from those block
identities and the Clifford anticommutator on the positive chirality space.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Volume

variable {E H V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Square of Γ(a)Γ(u) - ⟪a,u⟫ I. -/
lemma blade (A U K : Op E) {p q s : ℝ}
    (ha : ∀ x, A (A x) = p • x) (hu : ∀ x, U (U x) = q • x)
    (h : ∀ x, U (A x) + A (U x) = (2 * s) • x)
    (hk : ∀ x, K x = A (U x) - s • x) (x : E) :
    K (K x) = (s ^ 2 - p * q) • x := by
  rw [hk, hk, map_sub, map_smul, eq_sub_of_add_eq (h (U x)), hu, map_smul,
    map_sub, map_sub, map_smul, map_smul, map_smul, ha]
  module

/-- A positive chirality vector from one unit reversion of the orientation. -/
lemma positive_sector [Nontrivial E] (F G : Op E)
    (hf : ∀ x, F (F x) = x) (hg : ∀ x, G (G x) = x)
    (anti : ∀ x, F (G x) = -G (F x)) :
    ∃ x, ⟪x, x⟫ = 1 ∧ F x = x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have aux : ∃ w, w ≠ 0 ∧ F w = w := by
    by_cases h : F v + v = 0
    · have neg : F v = -v := eq_neg_of_add_eq_zero_left h
      refine ⟨G v, fun z => hv ?_, by rw [anti, neg, map_neg, neg_neg]⟩
      rw [← hg v, z, map_zero]
    · exact ⟨_, h, by rw [map_add, hf, add_comm]⟩
  obtain ⟨w, hw, he⟩ := aux
  refine ⟨‖w‖⁻¹ • w, ?_, by rw [map_smul, he]⟩
  rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow]

def area (a u : V) : ℝ := ⟪a, a⟫ * ⟪u, u⟫ - ⟪a, u⟫ ^ 2

def minor (a b u v : V) : ℝ := ⟪a, b⟫ * ⟪u, v⟫ - ⟪a, v⟫ * ⟪b, u⟫

/-- In an adapted orthonormal basis, U and W are the two orthogonal
coordinate bivectors. The mixed terms M cancel. -/
theorem chirality (U W M K L : Op E) (y : E) (κ δ ν : ℝ)
    (hu : U (U y) = -y) (hw : U (W y) = y) (hw' : W (U y) = y)
    (hm : U (M y) = -M (U y))
    (hk : ∀ z, K z = κ • U z)
    (hl : ∀ z, L z = δ • U z + M z + ν • W z) :
    K (L y) + L (K y) = (2 * (κ * ν - κ * δ)) • y := by
  simp only [hk, hl, map_smul, map_add, hu, hw, hw', hm]
  module

/-- The receiver block. K and L are the two Alice bivectors. -/
structure Block (a b u v : V) (ω : ℝ) (R : Op H) (x : E) where
  j : E →ₗ[ℝ] H
  l : E →ₗ[ℝ] H
  K : Op E
  L : Op E
  m : ℝ
  unit : ⟪j x, j x⟫ = 1
  orth : ∀ y, ⟪j x, l y⟫ = 0
  norm : m ^ 2 = (⟪a, b⟫ + ⟪u, v⟫) ^ 2 + (⟪a, v⟫ - ⟪b, u⟫) ^ 2
  left : ∀ y, R (j y) = l (m • y + (K y - L y))
  right : ∀ y, R (l y) = j (m • y - (K y - L y))
  kk : K (K x) = (-area a u) • x
  ll : L (L x) = (-area b v) • x
  orient : K (L x) + L (K x) = (2 * (ω - minor a b u v)) • x

variable {a b u v : V} {ω : ℝ} {R : Op H} {x : E}

theorem Block.square (B : Block a b u v ω R x) :
    R (R (B.j x)) = (rad a b u v + 2 * ω) • B.j x := by
  rw [B.left, B.right, ← map_smul]
  apply congrArg B.j
  have h : B.m ^ 2 + area a u + area b v + 2 * (ω - minor a b u v) =
      rad a b u v + 2 * ω := by
    rw [B.norm]
    unfold area minor rad
    ring
  simp only [map_add, map_sub, map_smul, B.kk, B.ll]
  rw [← h, eq_sub_of_add_eq B.orient]
  module

theorem Block.moments (B : Block a b u v ω R x) :
    ∃ y : H, ⟪y, y⟫ = 1 ∧ ⟪y, R y⟫ = 0 ∧
      R (R y) = (rad a b u v + 2 * ω) • y :=
  ⟨B.j x, B.unit, by rw [B.left, B.orth], B.square⟩


/-- A unit state whose scores fail every branch with the stated weight budget.
The block identities and the score representation are explicit inputs. -/
theorem separate {I : Type*} [Fintype I] (n : I → V) (μ w : I → ℝ)
    (hm : ∀ i, 0 < μ i) (hM : ∀ y : V, ∑ i, μ i * ⟪n i, y⟫ ^ 2 ≤ ‖y‖ ^ 2)
    (s : H → I → ℝ) (N R : Op H) (score : ∀ z, ∑ i, w i * s z i = ⟪z, N z⟫)
    (a b c d : V) (he : ⟪a + b, a + b⟫ = 1) (hc : ⟪c, a + b⟫ = 0)
    (hp : 0 < ⟪a, a + b⟫)
    (h : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫)
    {vol : ℝ} (hvol : 0 < vol) (x : E) :
    let t := vol / (2 + 2 * vol)
    Block a b (t • c) (t ^ 2 • d) (t ^ 3 * vol) R x →
    (∀ y, N (N y) = base a b (t • c) (t ^ 2 • d) • y + (2 : ℝ) • R y) →
    (∑ i, w i ^ 2 / μ i) ≤ 1 + t ^ 2 + t ^ 4 →
    ∃ z : H, ⟪z, z⟫ = 1 ∧ (∑ i, w i ^ 2 / μ i) < (∑ i, w i * s z i) ^ 2 ∧
      ∀ (k : I → Prop) [DecidablePred k], (∑ i, if k i then μ i else 0) ≤ 1 →
        ¬ ∃ y, Balance.Branch n k (s z) y := by
  intro t blk hsq budget
  obtain ⟨v, hv, hz, hvv⟩ := blk.moments
  rw [← mul_assoc (2 : ℝ)] at hvv
  obtain ⟨z, hu, high⟩ := gain a b c d he hc hp h hvol N R v hv hz hvv hsq
  have g : (∑ i, w i ^ 2 / μ i) < (∑ i, w i * s z i) ^ 2 := by
    rw [score]
    have ht : 0 < t ^ 4 := pow_pos (scale hvol).1 _
    exact lt_of_le_of_lt budget (lt_trans (by linarith only [ht]) high)
  refine ⟨z, hu, g, ?_⟩
  intro k _ hk bad
  obtain ⟨y, hy⟩ := bad
  exact g.not_ge (branch_bound hm hM k hk hy w)

end CHSH.Quantum.Volume
