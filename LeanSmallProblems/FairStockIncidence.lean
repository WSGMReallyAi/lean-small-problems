module

public import LeanSmallProblems.FairStockReach

/-! Incidence accounting with repetitions. A person is charged in
proportion to the number of goods beyond their first good. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]


variable [Finite G]

open Classical in
lemma stock_formula (w : Feasible W) (l : ∀ j, (W j).Nonempty) (D : Set I) :
    Excess W D = ∑ j, if j ∈ D then (W j).ncard - 1 else 0 := by
  classical
  let Z (j : I) := if j ∈ D then W j else ∅
  have z (i) : Z i ⊆ W i := by
    unfold Z
    split
    · exact Subset.rfl
    · exact empty_subset _
  have e : Feasible Z := fun {i j _} u v ↦ w (z i u) (z j v)
  have f : (⋃ j, Z j) = Items W D := by ext x; simp [Z,Items]
  have h (j) : (Z j).ncard = (if j ∈ D then (W j).ncard - 1 else 0) +
      (if j ∈ D then 1 else 0) := by
    by_cases d : j ∈ D
    · have := (ncard_pos (toFinite _)).mpr (l j)
      simp only [Z,ite_eq_left d]; omega
    simp [Z,d]
  have b := e.sum_sizes
  have a : Finset.univ.filter (· ∈ D) = D.toFinset := by ext; simp
  rw [f,excess_eq w l] at b
  simp only [h,Finset.sum_add_distrib,← Finset.sum_filter,a,
    Finset.sum_const,smul_eq_mul,mul_one,← ncard_eq_toFinset_card'] at b
  rw [← Finset.sum_filter,a]
  omega

lemma stock_sum (w : Feasible W) (l : ∀ j, (W j).Nonempty) :
    ∑ j, ((W j).ncard - 1) = Nat.card G - Nat.card I - (Free W).ncard := by
  classical
  have e := stock_add w l univ
  rw [compl_univ,stock_formula w l,stock_formula w l] at e
  simp only [mem_univ,ite_true,notMem_empty,ite_false,Finset.sum_const_zero,add_zero] at e
  omega

variable {Z₀ : Type*} [Fintype Z₀] {D₀ : Z₀ → Set I}

theorem stock_incidence (w : Feasible W) (l : ∀ j, (W j).Nonempty) (D₀ : Z₀ → Set I) :
    ∑ z, Excess W (D₀ z) = ∑ j, {z | j ∈ D₀ z}.ncard * ((W j).ncard - 1) := by
  classical
  simp only [stock_formula w l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have a : Finset.univ.filter (fun z ↦ j ∈ D₀ z) = {z | j ∈ D₀ z}.toFinset :=
    by ext; simp
  rw [← Finset.sum_filter,a,Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card']

omit [Fintype I] in
theorem stock_upper [Finite I] (w : Feasible W) (l : ∀ j, (W j).Nonempty)
    (h : ∀ j, 1 < (W j).ncard → {z | j ∈ D₀ z}.ncard ≤ d) :
    ∑ z, Excess W (D₀ z) ≤ d * (Nat.card G - Nat.card I - (Free W).ncard) := by
  let := Fintype.ofFinite I
  rw [stock_incidence w l,← stock_sum w l,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases m : 1 < (W j).ncard
  · exact Nat.mul_le_mul_right _ (h _ m)
  rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero,Nat.mul_zero]

end FairMany.Tariff
