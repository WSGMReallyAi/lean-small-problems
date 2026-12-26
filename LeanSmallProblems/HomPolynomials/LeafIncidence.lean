module

public import LeanSmallProblems.HomPolynomials.Profile
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# From arbitrary ordered edges to unmarked columns of degree two

For every original edge, add a private leaf at its left end. Take the
ordinary incidence matrix. The new rows are the old vertices and leaves.
Columns are indexed by original edges paired with a bit. See hom-leaf.md.
-/
@[expose] public section
namespace HomLeaf
open Finset HomProfile Function

variable {A B E I J K : Type*}

abbrev Row (A B E : Type*) := A ⊕ B ⊕ E
abbrev Col (E : Type*) := E × Bool

def left (l : E → A) (r : E → B) (z : Col E × Bool) : Row A B E :=
  if z.2 then .inl (l z.1.1)
  else if z.1.2 then .inr (.inr z.1.1) else .inr (.inl (r z.1.1))

theorem distinct (l : E → A) (r : E → B) (j : Col E) :
    left l r (j,true) ≠ left l r (j,false) := by
  simp only [left,ite_true,Bool.false_eq_true,ite_false]
  split <;> simp

variable [Fintype A] [Fintype B] [Fintype E]

theorem volume :
    Fintype.card (Row A B E) + Fintype.card (Col E) =
    Fintype.card A + Fintype.card B + 3 * Fintype.card E := by
  simp only [Row,Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  ring

section
variable [CommSemiring K] [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq E]

def gram (X : I → J → K) (i j : I) := ∑ k, X i k * X j k

def scale (Y : I → I → K) (i j : I) := (∑ k, Y i k) * Y i j

/-- Sum out the new columns first, then the private leaves. The resulting
matrix does not depend on the graph. -/
theorem transfer (l : E → A) (r : E → B) (X : I → J → K) :
    hom (left l r) Prod.fst X = hom l r (scale (gram X)) := by
  unfold hom
  let d := (Equiv.sumArrowEquivProdArrow A (B ⊕ E) I).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow B E I))
  have splitSum (P : (Row A B E → I) → K) :
      ∑ x, P x = ∑ f : A → I, ∑ g : B → I, ∑ h : E → I,
        P (Sum.elim f (Sum.elim g h)) := by
    simp only [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv d.symm _ _ fun _ => rfl).symm
  rw [splitSum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
  have inner (x : Row A B E → I) :
      (∑ g : Col E → J, ∏ e : Col E × Bool, X (x (left l r e)) (g e.1)) =
      ∏ e : Col E, gram X (x (left l r (e,true))) (x (left l r (e,false))) := by
    unfold gram
    rw [Fintype.prod_sum (κ := fun _ : Col E => J)]
    simp only [Fintype.prod_prod_type (α₁ := Col E), Fintype.prod_bool]
  simp_rw [inner]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,left,ite_true,Bool.false_eq_true,
    ite_false,Sum.elim_inl,Sum.elim_inr,scale,sum_mul]
  rw [Fintype.prod_sum (κ := fun _ : E => I)]

end

variable [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype J]

section
variable {P Q : Type*} [Fintype P] [Fintype Q] [CommSemiring K]

/-- Only one rectangular block of a larger matrix contributes. -/
theorem restrict (l : E → A) (r : E → B) (hl : Surjective l) (hr : Surjective r)
    (i : I ↪ P) (j : J ↪ Q) (X : I → J → K) (Y : P → Q → K)
    (block : ∀ a b, X a b = Y (i a) (j b))
    (rest : ∀ a b, Y a b ≠ 0 → a ∈ Set.range i ∧ b ∈ Set.range j) :
    hom l r X = hom l r Y := by
  unfold hom
  simp only [← Fintype.sum_prod_type']
  apply Fintype.sum_of_injective
    (fun z : (A → I) × (B → J) => (i ∘ z.1, j ∘ z.2))
  · intro z w eq
    exact Prod.ext (i.injective.comp_left (congrArg Prod.fst eq))
      (j.injective.comp_left (congrArg Prod.snd eq))
  · intro z no
    by_contra nz
    have hit (e : E) := rest (z.1 (l e)) (z.2 (r e)) (fun h =>
      nz (prod_eq_zero (mem_univ e) h))
    have x (a : A) : z.1 a ∈ Set.range i := by
      obtain ⟨e,rfl⟩ := hl a
      exact (hit e).1
    have y (b : B) : z.2 b ∈ Set.range j := by
      obtain ⟨e,rfl⟩ := hr b
      exact (hit e).2
    exact no ⟨(fun a => (x a).choose,fun b => (y b).choose),
      Prod.ext (funext fun a => (x a).choose_spec) (funext fun b => (y b).choose_spec)⟩
  · intro z
    exact prod_congr rfl fun _ _ => block _ _

end

variable [CommRing K]

def signed (W : I → J → K) (i : I × Bool) (j : J) :=
  if i.2 then W i.1 j else -W i.1 j

abbrev Color (I J : Type*) := (I × Bool) ⊕ J

def cross (W : I → J → K) : Color I J → Color I J → K
  | .inl i, .inr j => signed W i j
  | .inr j, .inl i => signed W i j
  | _, _ => 0

def normal (W : I → J → K) (i : I) (j : J) := (∑ k, W i k) * W i j

/-- Two copies of each left colour cancel on the opposite orientation. -/
theorem reverseEval (l : E → A) (r : E → B) (hl : Surjective l) (hr : Surjective r)
    (W : I → J → K) :
    hom l r (scale (cross W)) = hom l r (normal W) * (2 : K) ^ Fintype.card A := by
  let i : I × Bool ↪ Color I J := ⟨Sum.inl,Sum.inl_injective⟩
  let j : J ↪ Color I J := ⟨Sum.inr,Sum.inr_injective⟩
  have eq : hom l r (fun a : I × Bool => fun b : J => normal W a.1 b) =
      hom l r (scale (cross W)) := by
    apply restrict l r hl hr i j
    · rintro ⟨a,c⟩ b
      cases c <;> simp [i,j,scale,Fintype.sum_sum_type,cross,normal,signed]
    · rintro (a|a) (b|b) h
      · simp [scale,cross] at h
      · exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      · simp [scale,Fintype.sum_sum_type,cross,Fintype.sum_prod_type,signed] at h
      · simp [scale,cross] at h
  rw [← eq]
  unfold hom
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow A (fun _ => I) (fun _ => Bool)).symm]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, sum_const, card_univ,
    Fintype.card_pi, Fintype.card_bool, prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_sum,mul_comm]

section
variable [DecidableEq J]

def factor (W : I → J → K) (u h : K) : Color I J → J × Bool → K
  | .inl i, (j,true) => signed W i j
  | .inl i, (j,false) => u * signed W i j
  | .inr i, (j,true) => if i = j then h else 0
  | .inr i, (j,false) => if i = j then -u * h else 0

omit [Fintype I] in
/-- Explicit rectangular Gram factor over any ring containing i and 1/2. -/
theorem factor_gram (W : I → J → K) (u h : K) (hu : u * u = -1) (hh : h + h = 1) :
    gram (factor W u h) = cross W := by
  have cancel (a b : K) : a * b + u * a * (u * b) = 0 := by
    rw [show u * a * (u * b) = (u*u)*(a*b) by ring,hu]
    ring
  have pair (a : K) : a * h + u * a * (-u * h) = a := by
    rw [show u * a * (-u * h) = -(u*u)*(a*h) by ring,hu]
    rw [neg_neg,one_mul,← mul_add,hh,mul_one]
  funext i j
  rw [gram,Fintype.sum_prod_type]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [factor,cross,cancel]
    | inr j =>
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · simp only [Fintype.sum_bool,factor,ite_true,cross,pair]
      · intro k _ ne
        simp [factor,Ne.symm ne]
  | inr i =>
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · cases j with
      | inl j =>
        simp only [Fintype.sum_bool,factor,ite_true,cross]
        rw [mul_comm h, mul_comm (-u*h),pair]
      | inr j =>
        by_cases eq : j = i
        · simp [factor,cross,eq,cancel]
        · simp [factor,cross,eq]
    · intro k _ ne
      simp [factor,Ne.symm ne]

theorem from_block [DecidableEq E] (l : E → A) (r : E → B)
    (hl : Surjective l) (hr : Surjective r)
    (W : I → J → K) (u h : K) (hu : u * u = -1) (hh : h + h = 1) :
    hom (left l r) Prod.fst (factor W u h) =
      hom l r (normal W) * (2 : K) ^ Fintype.card A := by
  rw [transfer,factor_gram W u h hu hh,reverseEval l r hl hr]
end

end HomLeaf
