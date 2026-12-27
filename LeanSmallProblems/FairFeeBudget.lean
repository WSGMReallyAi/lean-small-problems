module

public import LeanSmallProblems.FairFeeRule

/-! The whole unused allowance can be spent at only one agent. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

theorem Rule.allow (r : Rule u F p w k) (x : Feasible X) (m : Meets u F X) (i : I) :
    cost w (X i) ≤ p i + 1 + k ∧
    (p i + 1 + k ≤ cost w (X i) →
      Nat.card G + ∑ a, w a = Nat.card I + ∑ j, p j + k ∧
      ∀ j, j ≠ i → Rate w (p j) (X j)) := by
  classical
  let f j := p j + 1 + if j = i then k else 0
  have e : ∑ j, f j = Nat.card I + ∑ j, p j + k := by
    unfold f
    rw [Finset.sum_add_distrib,norm]
    simp
  have t := total w x
  have v := r.bound
  have c (j) (n : j ≠ i) : f j ≤ cost w (X j) := by
    simpa [f,n] using (r.law _ x m j).1
  have z (d : p i + 1 + k ≤ cost w (X i)) :
      Nat.card G + ∑ a, w a = Nat.card I + ∑ j, p j + k ∧ ∀ j, f j = cost w (X j) := by
    have g (j) (_ : j ∈ Finset.univ) : f j ≤ cost w (X j) := by
      by_cases l : j = i
      · subst j; simpa [f] using d
      exact c j l
    have := Finset.sum_le_sum g
    exact ⟨by omega,fun j ↦ (Finset.sum_eq_sum_iff_of_le g).mp
      (by omega) j (Finset.mem_univ _)⟩
  constructor
  · by_contra! d
    have := (z d.le).2 i
    simp [f] at this
    omega
  intro d
  exact ⟨(z d).1,fun j n ↦ (r.law _ x m j).2 (by simpa [f,n] using ((z d).2 j).symm)⟩

omit [Fintype I] in
lemma charge (v : ∀ z ∈ A, z ∈ marked w) (e : A.ncard = k + 1) (b : 0 < k)
    (h : k < r → ∃ z ∈ A, r ≤ w z) : r < extra w A := by
  classical
  by_cases d : k < r
  · obtain ⟨z,t,a⟩ := h d
    obtain ⟨y,g⟩ := one_lt_ncard_iff_nontrivial.mp (show 1 < A.ncard by omega)
      |>.exists_ne z
    have s := item (w := w) (show y ∈ A \ {z} from ⟨g.1,g.2⟩)
    have l : 0 < w y := v _ g.1
    have q := super_extra w _ _ (show Disjoint (A \ {z}) {z} from
      disjoint_left.mpr fun _ c ↦ c.2)
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr t)] at q
    have o := item (w := w) (mem_singleton z)
    omega
  have s : (∑ _z ∈ A.toFinset, 1 : ℕ) ≤ extra w A :=
    Finset.sum_le_sum fun z t ↦ show 0 < w z from v z (mem_toFinset.mp t)
  rw [Finset.sum_const,smul_eq_mul,mul_one,← ncard_eq_toFinset_card'] at s
  omega

end FairMany.Fee
