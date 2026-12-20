module

public import LeanSmallProblems.FairReserveMatching
public import LeanSmallProblems.FairLabelDensity

/-! Counterexamples using only one common good at every even population. -/
@[expose] public section
namespace FairMany
open Reserve Set

variable {g n k m : ℕ}

def reserveSupply (n k : ℕ) := n / 2 * (4*k+3) + 1 + n % 2 * (3*k+1)

theorem Ordinary.reserve_even (k : ℕ) (hg : 0 < g) :
    Ordinary.Fails (2*g) (g*(4*k+3)+1) k := by
  let K (_ : Fin g) (_ : Bool) := k
  let e : Fin g × Bool ≃ Fin (2*g) := Fintype.equivOfCardEq (by simp [mul_comm])
  have : Nonempty (Fin g) := Fin.pos_iff_nonempty.mp hg
  have size : minimum K < Nat.card (Fin (g*(4*k+3)+1)) := by
    simp [minimum,K,show 2*(k+k)+3 = 4*k+3 by omega]
  obtain ⟨u,m,_,_,no⟩ := matching e size
  have : Nonempty (Fin (2*g)) := Fin.pos_iff_nonempty.mp (by omega)
  intro h
  obtain ⟨X,p,po,f⟩ := h.solve m
  have ef := Observers.ef (by decide : 0 < 1) f
  exact no ⟨X,p,po,fun j i ↦ ef _ _⟩

theorem Ordinary.reserve_failure (hn : 2 ≤ n) (hm : reserveSupply n k ≤ m) :
    Ordinary.Fails n m k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have x := Ordinary.reserve_even k (show 0 < n/2 by omega)
  unfold reserveSupply at hm
  by_cases e : n%2 = 0
  · rw [show 2*(n/2) = n by omega] at x
    exact fun h ↦ x (Ordinary.pull (Nat.card_fin _) (by rw [Nat.card_fin]; omega) h)
  have t := x.add (by omega)
  rw [show 2*(n/2)+1 = n by omega] at t
  rw [show n%2 = 1 by omega,one_mul] at hm
  exact fun h ↦ t (Ordinary.pull (Nat.card_fin _) (by rw [Nat.card_fin]; omega) h)

theorem Ordinary.reserve_counterexample (hn : 2 ≤ n) (hm : reserveSupply n k ≤ m) :
    ∃ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ EF k u Y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := Ordinary.reserve_failure hn hm
  unfold Ordinary.Fails Grouped at h
  rw [cover_iff_dr] at h
  simp only [not_forall,exists_prop] at h
  obtain ⟨u,hu,z,dr,fail⟩ := h
  refine ⟨u,hu,z,dr,?_⟩
  rintro ⟨Y,p,po,f⟩
  exact fail ⟨Y,p,po,f.observers⟩

theorem reserve_upper (hn : 2 ≤ n) : firstBad n k ≤ reserveSupply n k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  apply failure_le
  intro yes
  obtain ⟨u,hu,_,_,bad⟩ := Ordinary.reserve_counterexample hn (le_refl (reserveSupply n k))
  obtain ⟨Y,p,po,f⟩ := yes.solve (Nat.card_fin _) (Nat.card_fin _).le hu
  exact bad ⟨Y,p,po,f.ef⟩

end FairMany
