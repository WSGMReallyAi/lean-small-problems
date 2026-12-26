module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Ring

/-! # Recovering signed coefficients in a rank-two chart

An additive column of a regular matrix is accessible by keeping a singleton
column colour. Summing over its unknown identity is still injective.
See notes/hom-cover.md. -/

@[expose] public section
namespace HomOuter
open Finset

theorem rectangle {A B : Type*} (r : Finset A) (s : Finset B) (x : A → ℤ) (y : B → ℤ)
    (d : ℤ) :
    ∑ i ∈ r, ∑ j ∈ s, (d + x i * y j) =
      d * r.card * s.card + (∑ i ∈ r, x i) * (∑ j ∈ s, y j) := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

variable {J E I M K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
theorem unique {y : J → ℤ} {o : J} (gap : ∀ j, j ≠ o → 1 < (y j).natAbs)
    (s : Finset E) (m : E → M) (x : E → I → ℤ)
    (distinct : ∀ a ∈ s, ∀ b ∈ s, m a = m b → x a = x b → a = b)
    {a : E} (ha : a ∈ s) {i : I} (pos : 0 < (x a i).natAbs)
    (small : ∀ b ∈ s, 0 < (x b i).natAbs → (x a i).natAbs ≤ (x b i).natAbs)
    {b : E} (hb : b ∈ s) {j : J} (unit : y o = 1)
    (mk : m b = m a) (eq : ∀ k, x b k * y j = x a k) : b = a ∧ j = o := by
  have jo : j = o := by
    by_contra ne
    rw [← eq i,Int.natAbs_mul] at pos
    have pw := Nat.pos_of_mul_pos_right pos
    have less := Nat.mul_lt_mul_of_pos_left (gap j ne) pw
    rw [Nat.mul_one,← Int.natAbs_mul,eq] at less
    exact less.not_ge (small _ hb pw)
  subst j
  exact ⟨distinct b hb a ha mk (funext fun k => by simpa [unit] using eq k),rfl⟩

open scoped Classical in
/-- A nonempty signed table survives summation over the colours of a
singleton column. The tags m may for example be the row class sizes. -/
theorem recover (s : Finset E) (ne : s.Nonempty) (t : Finset J) (o : J)
    (ho : o ∈ t) (y : J → ℤ) (unit : y o = 1)
    (gap : ∀ j, j ≠ o → 1 < (y j).natAbs)
    (m : E → M) (x : E → I → ℤ) (c : E → K) (nz : ∀ a ∈ s, c a ≠ 0)
    (distinct : ∀ a ∈ s, ∀ b ∈ s, m a = m b → x a = x b → a = b) :
    ∃ a ∈ s, (∑ z ∈ (s ×ˢ t) with m z.1 = m a ∧ ∀ k, x z.1 k * y z.2 = x a k,
      c z.1) ≠ 0 := by
  classical
  by_cases h : ∃ i, ∃ a ∈ s, 0 < (x a i).natAbs
  · obtain ⟨i,u,hu,pu⟩ := h
    let D := s.filter fun a => 0 < (x a i).natAbs
    obtain ⟨a,ha,small⟩ := D.exists_min_image (fun a => (x a i).natAbs)
      ⟨u,mem_filter.mpr ⟨hu,pu⟩⟩
    obtain ⟨as',pos⟩ := mem_filter.mp ha
    refine ⟨a,as',?_⟩
    rw [sum_eq_single_of_mem (a,o) (by simp [as',ho,unit]) (fun z hz diff => ?_)]
    · exact nz a as'
    obtain ⟨hz,mark,eq⟩ := mem_filter.mp hz
    exact (diff (Prod.ext_iff.mpr (unique gap s m x distinct as' pos
      (fun b hb p => small b (mem_filter.mpr ⟨hb,p⟩)) (mem_product.mp hz).1 unit mark eq))).elim
  · have zero (a) (ha : a ∈ s) (k) : x a k = 0 := by
      by_contra n
      exact h ⟨k,a,ha,Int.natAbs_pos.mpr n⟩
    obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,?_⟩
    have same : (s ×ˢ t).filter (fun z => m z.1 = m a ∧ ∀ k, x z.1 k * y z.2 = x a k) =
        ({a} : Finset E) ×ˢ t := by
      ext ⟨b,j⟩
      simp only [mem_filter,mem_product,mem_singleton]
      constructor
      · rintro ⟨⟨hb,hj⟩,eq,_⟩
        exact ⟨distinct b hb a ha eq (funext fun k => by rw [zero b hb,zero a ha]),hj⟩
      · rintro ⟨rfl,hj⟩
        exact ⟨⟨ha,hj⟩,rfl,fun k => by rw [zero _ ha,zero_mul]⟩
    rw [same,sum_product,sum_singleton]
    change (∑ _j ∈ t, c a) ≠ 0
    rw [sum_const,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨o,ho⟩).ne') (nz _ ha)

end HomOuter
