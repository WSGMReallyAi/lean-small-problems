module
public import LeanSmallProblems.HomPolynomials.Profile
public import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Extracting the maximal subgraph of minimum degree k by a power-sum filter
Edges are instances, so the two incidence maps also cover parallel edges.
The matrix substitutions and the complexity application are in notes/hom-peel.md.
-/
@[expose] public section
namespace HomPeel
open Finset

variable {E A B I R : Type*} [DecidableEq A] [DecidableEq B]
variable (l : E → A) (r : E → B)

def deg (s : Finset E) (a : A) := (s.filter fun e => l e = a).card

def Thick (k : ℕ) (s : Finset E) : Prop :=
  (∀ a, deg l s a = 0 ∨ k ≤ deg l s a) ∧
  (∀ b, deg r s b = 0 ∨ k ≤ deg r s b)

theorem mono {s t : Finset E} (h : s ⊆ t) (a : A) :
    deg l s a ≤ deg l t a :=
  card_le_card (filter_subset_filter _ h)

theorem atEdge {k : ℕ} {s : Finset E} (h : ∀ a, deg l s a = 0 ∨ k ≤ deg l s a)
    {e : E} (he : e ∈ s) : k ≤ deg l s (l e) :=
  (h (l e)).resolve_left (Nat.ne_of_gt (card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩))

variable [DecidableEq E]

noncomputable def core (k : ℕ) (s : Finset E) : Finset E := by
  classical
  exact (s.powerset.filter (Thick l r k)).biUnion id

theorem greatest {k : ℕ} {s t : Finset E} (ht : t ⊆ s) (h : Thick l r k t) :
    t ⊆ core l r k s := by
  classical
  intro e he
  exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ht,h⟩,he⟩

theorem core_sub (k : ℕ) (s : Finset E) : core l r k s ⊆ s := by
  classical
  intro e he
  obtain ⟨t, ht, hi⟩ := mem_biUnion.mp he
  exact (mem_powerset.mp (mem_filter.mp ht).1) hi

theorem core_thick (k : ℕ) (s : Finset E) : Thick l r k (core l r k s) := by
  classical
  have both (e : E) (he : e ∈ core l r k s) :
      k ≤ deg l (core l r k s) (l e) ∧ k ≤ deg r (core l r k s) (r e) := by
    obtain ⟨t, ht, hi⟩ := mem_biUnion.mp he
    obtain ⟨sub,h⟩ := mem_filter.mp ht
    have inc := greatest l r (mem_powerset.mp sub) h
    exact ⟨(atEdge l h.1 hi).trans (mono l inc _), (atEdge r h.2 hi).trans (mono r inc _)⟩
  constructor
  · intro a
    by_cases hz : deg l (core l r k s) a = 0
    · exact .inl hz
    obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨h, rfl⟩ := mem_filter.mp he
    exact .inr (both e h).1
  · intro b
    by_cases hz : deg r (core l r k s) b = 0
    · exact .inl hz
    obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨h, rfl⟩ := mem_filter.mp he
    exact .inr (both e h).2

variable [Fintype A] [Fintype B] [Fintype I] [CommSemiring R]
def moment (z : I → R) (d : ℕ) := ∑ i, z i ^ d
def factor (z : I → R) (s : Finset E) :=
  (∏ a, moment z (deg l s a)) * (∏ b, moment z (deg r s b))

omit [DecidableEq E] in
theorem side (z : I → R) (s : Finset E) :
    (∑ f : A → I, ∏ e ∈ s, z (f (l e))) = ∏ a, moment z (deg l s a) := by
  unfold moment
  rw [Fintype.prod_sum (κ := fun _ => I)]
  refine sum_congr rfl fun f _ => ?_
  rw [← s.prod_fiberwise l (fun e => z (f (l e)))]
  refine prod_congr rfl fun a _ => ?_
  unfold deg
  rw [← prod_const]
  exact prod_congr rfl fun e he => by rw [(mem_filter.mp he).2]

/-- Expand the two edge modes and sum the copy indices. The base colors are fixed. -/
theorem expand (z : I → R) (s : Finset E) (h w : E → R) :
    (∑ f : A → I, ∑ g : B → I, ∏ e ∈ s,
      (z (f (l e)) * z (g (r e)) * h e + w e)) =
    ∑ t ∈ s.powerset, factor l r z t * ((∏ e ∈ t, h e) * ∏ e ∈ s \ t, w e) := by
  simp_rw [prod_add, prod_mul_distrib]
  simp_rw [show ∀ (u : (B → I) → Finset E → R),
    (∑ g, ∑ t ∈ s.powerset, u g t) = ∑ t ∈ s.powerset, ∑ g, u g t from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [factor, ← side l, ← side r, Fintype.sum_mul_sum]
  simp only [sum_mul, mul_assoc]

variable [NoZeroDivisors R] [Nontrivial R]

omit [DecidableEq E] in
theorem keep {z : I → R} {k : ℕ} (hz : ∀ d, moment z d ≠ 0 ↔ d = 0 ∨ k ≤ d)
    (s : Finset E) : factor l r z s ≠ 0 ↔ Thick l r k s := by
  simp only [factor, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const, hz, Thick]

theorem top {z : I → R} {k : ℕ} (hz : ∀ d, moment z d ≠ 0 ↔ d = 0 ∨ k ≤ d)
    (s : Finset E) (w : Finset E → R) :
    (∑ t ∈ s.powerset with (core l r k s).card ≤ t.card, factor l r z t * w t) =
    factor l r z (core l r k s) * w (core l r k s) := by
  rw [sum_eq_single (core l r k s)]
  · intro t ht ne
    obtain ⟨ht, le⟩ := mem_filter.mp ht
    have zero : factor l r z t = 0 := by
      by_contra hh
      exact ne (eq_of_subset_of_card_le (greatest l r (mem_powerset.mp ht)
        ((keep l r hz t).mp hh)) le)
    rw [zero, zero_mul]
  · intro hn
    exact (hn (mem_filter.mpr ⟨mem_powerset.mpr (core_sub l r k s),le_rfl⟩)).elim

def triple : Option Bool → ℤ
  | none => 2
  | some _ => -1

theorem three (d : ℕ) : moment triple d ≠ 0 ↔ d = 0 ∨ 2 ≤ d := by
  rw [moment, Fintype.sum_option, Fintype.sum_bool]
  simp only [triple]
  rcases d with _|d
  · norm_num
  rcases d with _|d
  · norm_num
  have h : (2 : ℤ) ^ (d+2) > 2 := by
    simpa using pow_lt_pow_right₀ (show (1:ℤ) < 2 by decide) (show 1 < d+2 by omega)
  have hl : 2 ≤ d+2 := by omega
  simp only [hl, or_true, iff_true]
  rcases neg_one_pow_eq_or ℤ (d+2) with he | he <;> rw [he] <;> omega

end HomPeel
