module

public import LeanSmallProblems.TopKVoting.SparseSwitch

/-! # Permuting a transversal independently for every zero

Rows and columns of each square correspond to the two selected
names. A designated transversal, allowed to depend on the zero, is
charged to the first name. The other entries use the second name.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRectangles
open SparseBlock SparseTerminal SparseSwitch

variable {B : Block} {a b : B.V → B.A} {U K : Type} [Fintype U] [Fintype K] [Nonempty K]

structure Grid (B : Block) (a b : B.V → B.A) (U K : Type) where
  cell : U × K × K ≃ B.V
  weight : U → ℝ
  first : U → K → B.A
  last : U → K → B.A
  weights : ∀ u x y, B.w (cell (u,x,y)) = weight u
  left : ∀ u x y, a (cell (u,x,y)) = first u y
  right : ∀ u x y, b (cell (u,x,y)) = last u x

namespace Grid
variable (G : Grid B a b U K)

open scoped Classical in
def use (π : U → Equiv.Perm K) (i : B.V) : ℝ :=
  if (G.cell.symm i).2.1 = π (G.cell.symm i).1 (G.cell.symm i).2.2 then 1 else 0

omit [Fintype U] [Fintype K] [Nonempty K] in
lemma cell_use [DecidableEq K] (π : U → Equiv.Perm K) (u : U) (x y : K) :
    G.use π (G.cell (u,x,y)) = if x = π u y then 1 else 0 := by
  simp [use]

variable (K) in
def part (_ : B.V) : ℝ := 1 / (Fintype.card K : ℝ)

omit [Fintype U] in
lemma part_range (i : B.V) : part K i ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  exact ⟨by unfold part; positivity,div_le_self zero_le_one h⟩

omit [Fintype U] in
theorem same [Finite U] (π : U → Equiv.Perm K) : Same B a b (part K) (G.use π) := by
  classical
  let := Fintype.ofFinite U
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  intro X
  constructor
  · rw [← G.cell.sum_comp,← G.cell.sum_comp (fun i => B.w i * part K i * X (a i))]
    simp only [Fintype.sum_prod_type,G.cell_use,G.weights,G.left]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm,sum_comm (f := fun _ y => G.weight u * part K (G.cell (u,_,y)) * X (G.first u y))]
    refine sum_congr rfl fun y _ => ?_
    simp only [part,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq',mem_univ,
      ite_true,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  rw [← G.cell.sum_comp,← G.cell.sum_comp (fun i => B.w i * part K i * X (b i))]
  simp only [Fintype.sum_prod_type,G.cell_use,G.weights,G.right]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  simp only [← Equiv.symm_apply_eq,part,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  field_simp

/- A line meeting a square in at most one cell can always be
covered by a permutation, with all endpoint marginals unchanged. -/
omit [Fintype U] [Fintype K] [Nonempty K] in
theorem through {s : B.A}
    (single : ∀ u x y x' y', risk B b s (G.cell (u, x, y)) →
      risk B b s (G.cell (u, x', y')) → x = x' ∧ y = y') :
    ∃ π : U → Equiv.Perm K, ∀ i, risk B b s i → G.use π i = 1 := by
  classical
  have one (u : U) : ∃ p : Equiv.Perm K, ∀ x y, risk B b s (G.cell (u,x,y)) → x = p y := by
    by_cases h : ∃ x y, risk B b s (G.cell (u,x,y))
    · obtain ⟨x,y,hxy⟩ := h
      refine ⟨Equiv.swap y x,fun x' y' h' => ?_⟩
      obtain ⟨rfl,rfl⟩ := single u x' y' x y h' hxy
      exact (Equiv.swap_apply_left _ _).symm
    push Not at h
    exact ⟨Equiv.refl _,fun x y hr => (h x y hr).elim⟩
  choose π hπ using one
  refine ⟨π,fun i hi => ?_⟩
  obtain ⟨⟨u,x,y⟩,rfl⟩ := G.cell.surjective i
  rw [cell_use,ite_eq_left (hπ u x y hi)]

omit [Fintype U] in
theorem estimate [Finite U] {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i, 0 < B.key i (a i) ∧ ∀ s, B.key i s ≤ B.key i (a i))
    (hb : ∀ i, 0 < B.key i (b i))
    (few : ∀ s, mass B s ≤ h ∨ ∃ π : U → Equiv.Perm K, ∀ i, risk B b s i → G.use π i = 1) :
    gain B a b (part K) (mass B) ≤ B.E + h * B.b := by
  classical
  apply reassignment ha hb (part_range (K := K))
  intro s
  have lim (π : U → Equiv.Perm K) (i) : G.use π i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold use; split <;> simp
  rcases few s with hs|⟨π,hπ⟩
  · let π : U → Equiv.Perm K := fun _ => Equiv.refl _
    refine ⟨G.use π,lim π,G.same π,le_trans ?_ hs⟩
    have sub : univ.filter (risk B b s) ⊆ names B s := fun i hi =>
      (mem_names _ _ _).mpr ((hb i).trans (mem_filter.mp hi).2)
    exact (sum_le_sum fun i _ => mul_le_of_le_one_right (B.w0 i)
      (sub_le_self _ (lim π i).1)).trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => B.w0 i)
  refine ⟨G.use π,lim π,G.same π,le_trans ?_ hh⟩
  exact sum_nonpos fun i hi => by simp [hπ i (mem_filter.mp hi).2]

omit [Nonempty K] in
theorem score {t u : ℝ} (ha : ∀ i, mass B (a i) = t) (hb : ∀ i, mass B (b i) = u) :
    gain B a b (part K) (mass B) =
      B.W * ((1 / (Fintype.card K : ℝ)) * t + (1 - 1 / (Fintype.card K : ℝ)) * u) := by
  simp only [gain,Block.W,part,ha,hb,← sum_mul,← mul_assoc,mul_add]

end Grid
end TopKVoting.SparseRectangles
