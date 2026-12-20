module

public import LeanSmallProblems.FairCloneDeck

/-! Quantitative recursion with a constant cost per layer. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

def Built (k n m : ℕ) :=
  ∃ G : Type, Finite G ∧ Nat.card G = m ∧ Nonempty (Seed G k n)

variable {m s : ℕ}

theorem initial (k : ℕ) : Built k 2 (2*k*2+4) :=
  ⟨Fin (4*k+4),inferInstance,by rw [Nat.card_fin]; omega,start (Nat.card_fin _)⟩

lemma Built.size (h : Built k n m) : 2*k*n+4 ≤ m := by
  obtain ⟨G,_,rfl,⟨P⟩⟩ := h
  exact P.goods

theorem Built.add (h : Built k n m) (a : Fin s) (r : Fin s → ℕ) (z : r a = 0)
    (cap : ∀ i, r i ≤ k) (stock : ∑ i, r i ≤ m) (e : ℕ) (t : e + ∑ i, r i = s) :
    Built k (n+s) (m+2*k*s+e) := by
  obtain ⟨G,f,rfl,⟨P⟩⟩ := h
  let H := Fin (2*k*s+e)
  obtain ⟨F⟩ := make_deck (H := H) a r z cap stock (by
    rw [Nat.card_fin,Nat.card_fin,Nat.mul_add,Nat.mul_one,Nat.mul_comm s]; omega)
    (by rw [Nat.card_fin,Nat.card_fin,Nat.mul_comm]; omega)
  refine ⟨G ⊕ H,inferInstance,by rw [Nat.card_sum,Nat.card_fin]; omega,?_⟩
  have q : Nat.card (Fin s) + n = n+s := by simp [Nat.add_comm]
  rw [← q]
  exact ⟨P.extend F⟩

/-- Leave the first block clear, reuse one original good in each other block. -/
theorem Built.layer (h : Built k n m) (hk : 1 ≤ k) (p : 0 < s) (q : s ≤ m + 1) :
    Built k (n+s) (m+2*k*s+1) := by
  let a : Fin s := ⟨0,p⟩
  let r i := if i = a then 0 else 1
  have sum : (∑ i, r i) + 1 = s := by
    have v (i) : r i + (if i = a then 1 else 0) = 1 := by unfold r; split <;> rfl
    have y := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ v i)
    simpa [Finset.sum_add_distrib] using y
  exact h.add a r (ite_eq_left rfl) (fun _ ↦ by unfold r; split <;> omega)
    (by omega) 1 (by omega)

/-- With room for a second reused good, the extra unit disappears. -/
theorem Built.flat (h : Built k n m) (hk : 2 ≤ k) (p : 2 ≤ s) (q : s ≤ m) :
    Built k (n+s) (m+2*k*s) := by
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  let r i := (if i = a then 0 else 1) + if i = b then 1 else 0
  have sum : ∑ i, r i = s := by
    have v (i) : r i + (if i = a then 1 else 0) = 1 + (if i = b then 1 else 0) := by
      unfold r; split_ifs <;> omega
    have y := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ v i)
    simpa [Finset.sum_add_distrib] using y
  exact h.add a r (by simp [r,ne]) (fun _ ↦ by unfold r; split_ifs <;> omega)
    (sum.trans_le q) 0 (by omega)

end FairMany.Clone
