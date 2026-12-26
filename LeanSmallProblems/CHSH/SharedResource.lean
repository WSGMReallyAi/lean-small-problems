module
public import LeanSmallProblems.CHSH.SharedPriceFan

/-! # Finite resource inequalities for arbitrary answer alphabets -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I J B K : Type*} [Fintype I] [Fintype J] [Fintype B] [Fintype K]

/-- Each label receives a nonnegative combination of columns of A.
The cost charged by C is shared between *all* the labels. -/
def Allocates (A : J → I → ℝ) (C : J → B → ℝ) (p : K → I → ℝ) (d : B → ℝ) : Prop :=
  ∃ x : K → J → ℝ, (∀ k, 0 ≤ x k) ∧
    (∀ k, p k ≤ ∑ j, x k j • A j) ∧ (∑ k, ∑ j, x k j • C j) ≤ d

/-- The same price w is used for every label. -/
def AtPrice (A : J → I → ℝ) (C : J → B → ℝ) (p : K → I → ℝ) (d w : B → ℝ) : Prop :=
  ∀ g : K → I → ℝ, (∀ k, 0 ≤ g k) → (∀ k j, g k ⬝ᵥ A j ≤ w ⬝ᵥ C j) →
    (∑ k, g k ⬝ᵥ p k) ≤ w ⬝ᵥ d

open scoped Classical in
/-- One column for each pair consisting of a label and an operation. -/
def charge (A : J → I → ℝ) (C : J → B → ℝ) (v : K × J) : (K × I) ⊕ B → ℝ :=
  Sum.elim (fun h => if v.1 = h.1 then A v.2 h.2 else 0) (-C v.2)

def demand (p : K → I → ℝ) (d : B → ℝ) : (K × I) ⊕ B → ℝ :=
  Sum.elim (Function.uncurry p) (-d)

omit [Fintype I] [Fintype B] in
theorem charge_le_iff (A : J → I → ℝ) (C : J → B → ℝ) (p : K → I → ℝ)
    (d : B → ℝ) (x : K × J → ℝ) :
    demand p d ≤ ∑ v, x v • charge A C v ↔
      (∀ k, p k ≤ ∑ j, x (k,j) • A j) ∧ (∑ k, ∑ j, x (k,j) • C j) ≤ d := by
  classical
  simp [Pi.le_def, Sum.forall, Prod.forall, Fintype.sum_prod_type, demand, charge,
    Finset.sum_apply, mul_ite, sum_ite_irrel]

omit [Fintype J] in
theorem price_charge (A : J → I → ℝ) (C : J → B → ℝ) (h : (K × I) ⊕ B → ℝ)
    (k : K) (j : J) :
    h ⬝ᵥ charge A C (k,j) =
      (fun i => h (.inl (k,i))) ⬝ᵥ A j - (fun b => h (.inr b)) ⬝ᵥ C j := by
  classical
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, charge, mul_ite,
    sum_ite_irrel, sub_eq_add_neg]

theorem price_demand (p : K → I → ℝ) (d : B → ℝ) (h : (K × I) ⊕ B → ℝ) :
    h ⬝ᵥ demand p d = (∑ k, (fun i => h (.inl (k,i))) ⬝ᵥ p k) -
        (fun b => h (.inr b)) ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, demand, sub_eq_add_neg]

theorem allocates_iff (A : J → I → ℝ) (C : J → B → ℝ) (p : K → I → ℝ) (d : B → ℝ) :
    Allocates A C p d ↔ ∀ w, 0 ≤ w → AtPrice A C p d w := by
  have lifting : Allocates A C p d ↔ ∃ x : K × J → ℝ, 0 ≤ x ∧
      demand p d ≤ ∑ v, x v • charge A C v := by
    constructor
    · rintro ⟨x, hx, h, he⟩
      exact ⟨Function.uncurry x, fun v => hx v.1 v.2, (charge_le_iff ..).mpr ⟨h, he⟩⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨Function.curry x, fun k j => hx (k,j), (charge_le_iff ..).mp h⟩
  rw [lifting, feasible_iff]
  constructor
  · intro h w hw g hg ha
    let q : (K × I) ⊕ B → ℝ := Sum.elim (Function.uncurry g) w
    have hq : 0 ≤ q := by
      rintro (⟨k,i⟩ | b)
      · exact hg k i
      · exact hw b
    have e := h q hq (by
      rintro ⟨k,j⟩ _
      rw [price_charge, sub_nonpos]
      exact ha k j)
    rw [price_demand, sub_nonpos] at e
    exact e
  · intro h q hq ha
    rw [price_demand, sub_nonpos]
    apply h (fun b => q (.inr b)) (fun b => hq (.inr b))
      (fun k i => q (.inl (k,i))) (fun k i => hq (.inl (k,i)))
    intro k j
    have e := ha (k,j) (mem_univ _)
    rwa [price_charge, sub_nonpos] at e

/-- Evaluating the charges on a price vector. -/
def billed (C : J → B → ℝ) : (B → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun w j := w ⬝ᵥ C j
  map_add' _ _ := by ext; apply add_dotProduct
  map_smul' _ _ := by ext; apply smul_dotProduct

/-- One nonnegative slack for each available operation. -/
def priced (A : J → I → ℝ) : (I ⊕ J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun x j := (fun i => x (.inl i)) ⬝ᵥ A j + x (.inr j)
  map_add' x y := by
    ext j
    change ((fun i => x (.inl i)) + (fun i => y (.inl i))) ⬝ᵥ A j + _ = _
    rw [add_dotProduct]
    simp
    ring
  map_smul' t x := by
    ext j
    change (t • fun i => x (.inl i)) ⬝ᵥ A j + _ = _
    rw [smul_dotProduct]
    simp [mul_add]

def earned (J : Type*) (p : I → ℝ) : (I ⊕ J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (fun i => x (.inl i)) ⬝ᵥ p
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

def bill (d : B → ℝ) : (B → ℝ) →ₗ[ℝ] ℝ where
  toFun w := w ⬝ᵥ d
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

omit [Fintype J] in
theorem price_as_lifts (A : J → I → ℝ) (C : J → B → ℝ) (p : K → I → ℝ) (d w : B → ℝ) :
    AtPrice A C p d w ↔
      TestLifts (priced A) (billed C) (fun k => earned J (p k)) (bill d) w := by
  constructor
  · intro h x hx
    apply h (fun k i => x k (.inl i)) (fun k i => (hx k).1 (.inl i))
    intro k j
    have e := congrFun (hx k).2 j
    change (fun i => x k (.inl i)) ⬝ᵥ A j + x k (.inr j) = w ⬝ᵥ C j at e
    exact (le_add_of_nonneg_right ((hx k).1 (.inr j))).trans e.le
  · intro h g hg ha
    let x (k : K) : I ⊕ J → ℝ := Sum.elim (g k) fun j => w ⬝ᵥ C j - g k ⬝ᵥ A j
    apply h x
    intro k
    constructor
    · rintro (i | j)
      · exact hg k i
      · exact sub_nonneg.mpr (ha k j)
    · ext j
      exact add_sub_cancel _ _

universe u

/-- A single finite list of aggregate prices works for *every* finite
number of labels, every target family and every resource budget. -/
theorem finite_resource_prices (A : J → I → ℝ) (C : J → B → ℝ) :
    ∃ R : Finset (B → ℝ), (∀ r ∈ R, 0 ≤ r) ∧
      ∀ {L : Type u} [Fintype L] (p : L → I → ℝ) (d : B → ℝ),
        Allocates A C p d ↔ ∀ r ∈ R, AtPrice A C p d r := by
  obtain ⟨R, hpos, h⟩ := finite_test_lifts.{u, _, _, _} (priced A) (billed C)
  refine ⟨R, hpos, ?_⟩
  intro L _ p d
  simp only [allocates_iff, price_as_lifts]
  exact h _ _

end CHSH.Quantum.Shared.Unified
