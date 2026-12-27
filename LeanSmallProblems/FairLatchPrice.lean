module

public import LeanSmallProblems.FairLatchReserve

/-! Scaled integral prices for arbitrary superadditive charges on goods. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


variable {w : Set G → ℕ} {a₀ : I → ℕ} {c : ℕ} {P : Finset I}

lemma super_lower (h : Super w) (d : A ⊆ B) : w A ≤ w B := by
  have l := h A (B \ A) (disjoint_left.mpr fun _ g t ↦ t.2 g)
  rw [show A ∪ B \ A = B by grind] at l
  omega

variable [Finite G]

lemma priced_stock (h : Super w) (c : ℕ) :
    Super (fun A ↦ c * A.ncard + w A) := by
  intro A B d
  dsimp
  rw [ncard_union_eq d,mul_add]
  have := h A B d
  omega

theorem payment_bound [Finite I] (h : Super w) (x : Feasible X)
    (m : ∀ i, (X i).Nonempty) (l : ∀ i ∈ P, c + a₀ i ≤ c * (X i).ncard + w (X i)) :
    c * Nat.card I + (∑ i ∈ P, a₀ i) + c * (Free X).ncard + w (Free X) ≤
      c * Nat.card G + w univ := by
  classical
  let := Fintype.ofFinite I
  let f (i) := c + if i ∈ P then a₀ i else 0
  have q (i) : f i ≤ c * (X i).ncard + w (X i) := by
    by_cases r : i ∈ P
    · simpa [f,r] using l i r
    have t : c * 1 ≤ c * (X i).ncard :=
      Nat.mul_le_mul_left c ((ncard_pos (by toFinite_tac)).mpr (m i))
    simp [f,r]; omega
  have y := charge (priced_stock h c) x q Finset.univ (Free X)ᶜ (fun i _ _ g t ↦ t i g)
  have z : ∑ i, (if i ∈ P then a₀ i else 0) = ∑ i ∈ P, a₀ i := by
    rw [← Finset.sum_filter]; simp
  have j : c * Nat.card I + (∑ i ∈ P, a₀ i) ≤ c * (Free X)ᶜ.ncard + w (Free X)ᶜ := by
    simpa [f,Finset.sum_add_distrib,z,Nat.card_eq_fintype_card,mul_comm] using y
  have k := h (Free X) (Free X)ᶜ disjoint_compl_right
  rw [union_compl_self] at k
  rw [← ncard_add_ncard_compl (Free X),mul_add]
  omega

end FairMany.Ceiling
