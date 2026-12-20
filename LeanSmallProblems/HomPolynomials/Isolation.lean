module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.CharZero.Infinite

/-!
# A coefficient that survives arbitrary cancellations

Each bipartite pattern has its own vertex sets. An auxiliary nonnegative integer
weight may depend on the pattern and on the entire coloring. A maximum-order
eligible pattern supplies a monomial which no other pattern can contribute to.
The application to graph minors is described in notes/hom-local.md.
-/

@[expose] public section
noncomputable section

namespace HomIsolation
open Function Finset MvPolynomial

structure Pattern where
  left : ℕ
  right : ℕ
  edges : Multiset (Fin left × Fin right)
  usedL : ∀ i, ∃ j, (i,j) ∈ edges
  usedR : ∀ j, ∃ i, (i,j) ∈ edges

namespace Pattern

def order (F : Pattern) := F.left + F.right

abbrev Paint (F G : Pattern) :=
  (Fin F.left → Fin G.left) × (Fin F.right → Fin G.right)

def painted (F G : Pattern) (p : F.Paint G) :=
  F.edges.map (Prod.map p.1 p.2)

def Iso (F G : Pattern) : Prop :=
  ∃ p : F.Paint G, Bijective p.1 ∧ Bijective p.2 ∧ F.painted G p = G.edges

/-- Matching every edge, including its multiplicity, forces both maps onto.
No unused vertices and a bound on total order suffice. -/
theorem rigidity {F G : Pattern} (p : F.Paint G) (le : F.order ≤ G.order)
    (matchEdges : F.painted G p = G.edges) : F.Iso G := by
  have l : Surjective p.1 := by
    intro i
    obtain ⟨j, hj⟩ := G.usedL i
    rw [← matchEdges, painted, Multiset.mem_map] at hj
    obtain ⟨e, _, h⟩ := hj
    exact ⟨e.1, congrArg Prod.fst h⟩
  have r : Surjective p.2 := by
    intro j
    obtain ⟨i, hi⟩ := G.usedR j
    rw [← matchEdges, painted, Multiset.mem_map] at hi
    obtain ⟨e, _, h⟩ := hi
    exact ⟨e.2, congrArg Prod.snd h⟩
  have hl := Fintype.card_le_of_surjective _ l
  have hr := Fintype.card_le_of_surjective _ r
  simp only [Fintype.card_fin] at hl hr
  unfold order at le
  exact ⟨p, (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨l, by simp only [Fintype.card_fin]; omega⟩,
    (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨r, by simp only [Fintype.card_fin]; omega⟩, matchEdges⟩

end Pattern

variable {K : Type*} [Field K]

/-- Sum of edge monomials indexed by all colorings, with arbitrary field
coefficients per graph and natural multiplicities per coloring. -/
def marked (s : Finset Pattern) (G : Pattern) (c : Pattern → K)
    (w : ∀ F : Pattern, F.Paint G → ℕ) :
    MvPolynomial (Fin G.left × Fin G.right) K :=
  ∑ F ∈ s, C (c F) * ∑ p : F.Paint G,
    monomial (F.painted G p).toFinsupp (w F p : K)

def copies (G F : Pattern) (w : F.Paint G → ℕ) : ℕ :=
  ∑ p : F.Paint G, if F.painted G p = G.edges then w p else 0

theorem marked_coeff (s : Finset Pattern) (G : Pattern) (c : Pattern → K)
    (w : ∀ F : Pattern, F.Paint G → ℕ) :
    (marked s G c w).coeff G.edges.toFinsupp =
      ∑ F ∈ s, c F * (copies G F (w F) : K) := by
  simp only [marked, coeff_sum, coeff_C_mul, coeff_monomial, copies, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_zero, EmbeddingLike.apply_eq_iff_eq]

/-- No restriction on the signs of c, nor on the number of patterns.
Only colorings of nonzero weight are subject to the order bound. -/
theorem isolate [CharZero K] {s : Finset Pattern} {G : Pattern} (c : Pattern → K)
    (w : ∀ F : Pattern, F.Paint G → ℕ) (mem : G ∈ s) (nz : c G ≠ 0)
    (unique : ∀ F ∈ s, F.Iso G → F = G)
    (maximal : ∀ F ∈ s, ∀ p, w F p ≠ 0 → F.order ≤ G.order)
    (hit : 0 < w G (id, id)) :
    (marked s G c w).coeff G.edges.toFinsupp ≠ 0 := by
  classical
  rw [marked_coeff, sum_eq_single_of_mem G mem]
  · apply mul_ne_zero nz
    apply Nat.cast_ne_zero.mpr
    have e : G.painted G (id, id) = G.edges := by
      change Multiset.map id G.edges = _
      simp
    have hs : w G (id,id) ≤ copies G G (w G) := by
      unfold copies
      apply le_trans _ (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ (id, id)))
      rw [ite_eq_left e]
    exact (hit.trans_le hs).ne'
  · intro F hf ne
    have z : copies G F (w F) = 0 := by
      apply sum_eq_zero
      intro p _
      split
      · rename_i h
        by_contra nonzero
        exact ne (unique F hf (Pattern.rigidity p (maximal F hf p nonzero) h))
      · rfl
    rw [z, Nat.cast_zero, mul_zero]

private lemma eval_edges {I : Type} [DecidableEq I] (x : I → K) (E : Multiset I) (a : K) :
    eval x (monomial E.toFinsupp a) = a * (E.map x).prod := by
  induction E using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have eq : i ::ₘ s = ({i} : Multiset I) + s := by simp
    have f : (i ::ₘ s).toFinsupp = Finsupp.single i 1 + s.toFinsupp := by
      rw [eq, map_add, Multiset.toFinsupp_singleton]
    have e : monomial (Finsupp.single i 1 + s.toFinsupp) a =
        X i * monomial s.toFinsupp a := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [f, e, map_mul, eval_X, ih, Multiset.map_cons, Multiset.prod_cons, mul_left_comm]

theorem eval_marked (s : Finset Pattern) (G : Pattern) (c : Pattern → K)
    (w : ∀ F : Pattern, F.Paint G → ℕ) (x : Fin G.left × Fin G.right → K) :
    eval x (marked s G c w) =
      ∑ F ∈ s, c F * ∑ p : F.Paint G, (w F p : K) * ((F.painted G p).map x).prod := by
  simp only [marked, map_sum, map_mul, eval_C, eval_edges]

/-- Pick an eligible pattern before the weights are supplied. For every
admissible weight system there is a specialization over the original field
making the scalar multiplier nonzero. -/
theorem choose_witness [CharZero K] (s : Finset Pattern) (c : Pattern → K)
    (eligible : Pattern → Prop) (ex : ∃ F ∈ s, eligible F)
    (nz : ∀ F ∈ s, c F ≠ 0)
    (distinct : ∀ F ∈ s, ∀ G ∈ s, F.Iso G → F = G) :
    ∃ G ∈ s, eligible G ∧ ∀ w : ∀ F : Pattern, F.Paint G → ℕ,
      (∀ F ∈ s, ∀ p, w F p ≠ 0 → eligible F) → 0 < w G (id, id) →
      ∃ x : Fin G.left × Fin G.right → K,
        (∑ F ∈ s, c F * ∑ p : F.Paint G, (w F p : K) * ((F.painted G p).map x).prod) ≠ 0 := by
  classical
  obtain ⟨G, mem, mx⟩ := (s.filter eligible).exists_max_image Pattern.order
    (by obtain ⟨F, hf, h⟩ := ex; exact ⟨F, mem_filter.mpr ⟨hf, h⟩⟩)
  obtain ⟨hg, eg⟩ := mem_filter.mp mem
  refine ⟨G, hg, eg, fun w supp hit => ?_⟩
  have h := isolate c w hg (nz G hg) (fun F hf => distinct F hf G hg)
    (fun F hf p hp => mx F (mem_filter.mpr ⟨hf, supp F hf p hp⟩)) hit
  by_contra! bad
  have zero : marked s G c w = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_marked, bad x, map_zero]
  exact h (by rw [zero]; simp)

end HomIsolation
