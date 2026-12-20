module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Separating degree profiles of bipartite homomorphism polynomials

The endpoints of each edge specify a bipartite multigraph, including repeated edges.
All identities work over an arbitrary commutative semiring unless stated otherwise.
One may use a polynomial ring for the entries. See notes/hom-profile.md for
the circuit argument and the characteristic-zero hypothesis it uses.
-/

@[expose] public section

namespace HomProfile

open Finset

variable {A B E I J U V R : Type*} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def degree (l : E → A) (a : A) : ℕ := #{e | l e = a}

/-- Evaluating the graph polynomial on a possibly rectangular matrix. -/
def hom [CommSemiring R] (l : E → A) (r : E → B) (X : I → J → R) : R :=
  ∑ f : A → I, ∑ g : B → J, ∏ e, X (f (l e)) (g (r e))

/-- The multiplier on one side is a product of power sums. -/
def tag [CommSemiring R] (l : E → A) (x : U → R) : R :=
  ∏ a, ∑ i, x i ^ degree l a

section
variable [CommSemiring R]

theorem tag_eq (l : E → A) (x : U → R) :
    tag l x = ∑ f : A → U, ∏ e, x (f (l e)) := by
  unfold tag
  rw [Fintype.prod_sum (κ := fun _ => U)]
  refine sum_congr rfl fun f _ => ?_
  rw [← univ.prod_fiberwise l (fun e => x (f (l e)))]
  refine prod_congr rfl fun a _ => ?_
  unfold degree
  rw [← prod_const]
  exact prod_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem rank_one (l : E → A) (r : E → B) (x : U → R) (y : V → R) :
    hom l r (fun i j => x i * y j) = tag l x * tag r y := by
  rw [tag_eq, tag_eq, Fintype.sum_mul_sum]
  simp only [hom, prod_mul_distrib]

/-- Product colors split independently on each side of the bipartition. -/
theorem tensor (l : E → A) (r : E → B) (X : I → J → R) (T : U → V → R) :
    hom l r (fun i : I × U => fun j : J × V => X i.1 j.1 * T i.2 j.2) =
      hom l r X * hom l r T := by
  unfold hom
  simp only [← Fintype.sum_prod_type']
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let e := (Equiv.prodCongr
      (Equiv.arrowProdEquivProdArrow A (fun _ => I) (fun _ => U))
      (Equiv.arrowProdEquivProdArrow B (fun _ => J) (fun _ => V))).trans
    (Equiv.prodProdProdComm _ _ _ _)
  apply Fintype.sum_equiv e
  intro z
  rw [prod_mul_distrib]
  rfl

theorem profile (l : E → A) (r : E → B) (X : I → J → R) (x : U → R) (y : V → R) :
    hom l r (fun i : I × U => fun j : J × V => X i.1 j.1 * (x i.2 * y j.2)) =
      hom l r X * (tag l x * tag r y) := by
  rw [← rank_one]
  exact tensor l r X (fun i j => x i * y j)

theorem clone (l : E → A) (r : E → B) (X : I → J → R) (U V : Type*)
    [Fintype U] [Fintype V] :
    hom l r (fun i : I × U => fun j : J × V => X i.1 j.1) =
      hom l r X * ((Fintype.card U : R) ^ Fintype.card A *
        (Fintype.card V : R) ^ Fintype.card B) := by
  simpa [tag] using profile l r X (fun _ : U => (1 : R)) (fun _ : V => (1 : R))

end

/-- Opposite coefficients on a graph and its transpose. -/
def diff [CommRing R] (l : E → A) (r : E → B) (X : I → J → R) : R :=
  hom l r X - hom r l X

/-- Two rectangular evaluations recover the original polynomial up to a scalar.
For U of size two and V of size one, the scalar is nonzero in characteristic
zero whenever the two sides have different numbers of vertices. -/
theorem recover [CommRing R] (l : E → A) (r : E → B) (X : I → J → R) (U V : Type*)
    [Fintype U] [Fintype V] :
    let a := Fintype.card A
    let b := Fintype.card B
    let u := (Fintype.card U : R)
    let v := (Fintype.card V : R)
    diff l r (fun i : I × U => fun j : J × V => X i.1 j.1) -
      (u ^ b * v ^ a) * diff l r X =
      (u ^ a * v ^ b - u ^ b * v ^ a) * hom l r X := by
  dsimp only [diff]
  rw [clone l r X U V, clone r l X U V]
  ring

end HomProfile
