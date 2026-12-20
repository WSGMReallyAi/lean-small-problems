module

public import LeanSmallProblems.FairCloneInterval
public import LeanSmallProblems.FairCloneUpper

/-! One extension for all market sizes. -/
@[expose] public section
namespace FairMany
open Clone

variable {n k m s h : ℕ}

theorem Clone.Built.direct (seed : Built k n m) (pos : 0 < s)
    (count : s * (2 * k) ≤ h) (low : s * (k + 1) + k ≤ h) (high : h ≤ s * (2 * k + 1)) :
    Built k (n + s) (m + h) := by
  obtain ⟨G,f,rfl,⟨P⟩⟩ := seed
  obtain ⟨F,_⟩ := (deck_iff (G := G) (H := Fin h) (k := k) (⟨0,pos⟩ : Fin s)
    (fun _ ↦ 0)).mpr (by simp [FitsReuse,count,low,high])
  refine ⟨G ⊕ Fin h,inferInstance,by rw [Nat.card_sum,Nat.card_fin],?_⟩
  have q : Nat.card (Fin s) + n = n + s := by simp [Nat.add_comm]
  rw [← q]
  exact ⟨P.extend F⟩

def directSupply (n k : ℕ) :=
  2 * k * n + 4 + if n = 2 then 0 else if k = 1 ∨ n = 3 then 1 else 0

theorem Clone.direct_build (hn : 2 ≤ n) (hk : 1 ≤ k) : Built k n (directSupply n k) := by
  by_cases e : n = 2
  · subst n; simpa [directSupply] using initial k
  let s := n - 2
  let d := if k = 1 ∨ n = 3 then 1 else 0
  have pos : 0 < s := by unfold s; omega
  have low : s * (k + 1) + k ≤ s * (2 * k) + d := by
    unfold d
    split
    · nlinarith
    · have : 2 ≤ s := by unfold s; omega
      have : 2 ≤ k := by omega
      nlinarith
  have eq : n = 2 + s := by unfold s; omega
  have size : directSupply n k = 2 * k * 2 + 4 + (s * (2 * k) + d) := by
    simp only [directSupply, e, ↓reduceIte]
    change 2 * k * n + 4 + d = _
    nth_rw 1 [eq]
    ring
  rw [size]
  exact eq.symm ▸ (initial k).direct pos (Nat.le_add_right _ d) low (by
    rw [Nat.mul_add,Nat.mul_one]; unfold d; split <;> omega)

theorem direct_upper (hn : 2 ≤ n) (hk : 1 ≤ k) : firstBad n k ≤ directSupply n k :=
  Ordinary.first_le hn ((direct_build hn hk).failure le_rfl)

theorem one_upper (hn : 2 ≤ n) : firstBad n 1 ≤ 2 * n + 5 := by
  refine (direct_upper hn le_rfl).trans ?_
  unfold directSupply; split <;> simp

end FairMany
