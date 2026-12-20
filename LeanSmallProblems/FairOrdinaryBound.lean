module

public import LeanSmallProblems.FairFourBound

/-! The saved good per four people persists under ordinary EFk, even
with normalized integer-valued diminishing returns. -/
@[expose] public section
namespace FairMany
open Set PairBlock

namespace Ordinary

variable {n m k a t : ℕ} {I G : Type} [Finite I] [Nonempty I] [Finite G]

def Fails (n m k : ℕ) := ¬ Grouped 1 (Fin n) (Fin m) k

lemma pull (people : Nat.card I = n) (supply : Nat.card G ≤ m)
    (h : Grouped 1 (Fin n) (Fin m) k) : Grouped 1 I G k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (people ▸ Nat.card_pos (α := I))
  exact restrict_grouped (J := Fin n) (H := Fin m) h
    (by rwa [Nat.card_fin]) (by rwa [Nat.card_fin]) le_rfl

lemma two : Fails 2 (4*k+4) k := by
  intro all
  have h := pull (I := Bool) (G := Fin (4*k+4)) (by simp) (by simp) all
  have u : Guaranteed Bool (Fin (4*k+4)) k := by
    apply (uniform_cover_iff k).mpr
    intro v hv
    obtain ⟨X,p,po,f⟩ := h.solve hv
    have fair := Observers.ef (by decide : 0 < 1) (k := k) (u := v) f
    refine ⟨X,p,po,fun j ↦ ?_⟩
    obtain ⟨D,d,c,w⟩ := fair (!j) j
    refine ⟨D,d,c,fun i ↦ ?_⟩
    by_cases e : i = j
    · rw [e]; exact (hv j).monotone sdiff_subset
    rwa [show i = !j by simp [Bool.eq_not_iff,e]]
  have b := bool_bound u
  rw [Nat.card_fin] at b
  split at b <;> omega

lemma four : Fails 4 (8*k+7) k := by
  intro all
  have h := pull (I := Bool × Bool) (by simp) (goods_size k).le all
  obtain ⟨Y,p,po,f⟩ := h.solve (u := utility (block k)) (fun i ↦ (block k i.1).strict i.2)
  exact four_bad k p po (Observers.ef (by decide : 0 < 1) f)

lemma Fails.join (x : Fails n m k) (y : Fails a t k) (pn : 0 < n) (pa : 0 < a) :
    Fails (n+a) (m+t) k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pn
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp pa
  intro h
  have both := pull (I := Fin n ⊕ Fin a) (G := Fin m ⊕ Fin t) (by simp) (by simp) h
  exact (sum_grouped both).elim x y

lemma Fails.add (x : Fails n m k) (pn : 0 < n) :
    Fails (n+1) (m+(3*k+1)) k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp pn
  intro h
  apply x
  apply Extension.entrant_grouped (H := Fin (3*k+1)) (t := 2*k+1) (by decide)
    (by rw [Nat.card_fin]; omega) (by rw [Nat.card_fin]; omega)
  exact pull (by simp) (by simp) h

/-- Use blocks of four and finish with at most one pair and one entrant. -/
theorem supply (hn : 2 ≤ n) : ∃ m, m + n / 4 ≤ badSupply n k ∧ Fails n m k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases b : 6 ≤ n
    · obtain ⟨m,t,x⟩ := ih (n-4) (by omega) (by omega)
      have bad := x.join four (by omega) (by decide)
      rw [Nat.sub_add_cancel (by omega : 4 ≤ n)] at bad
      refine ⟨_,?_,bad⟩
      unfold badSupply at t ⊢
      rw [show n/2 = (n-4)/2+2 by omega,Nat.add_mul,
        show n%2 = (n-4)%2 by omega]
      omega
    by_cases odd : n%2 = 1
    · obtain ⟨m,t,x⟩ := ih (n-1) (by omega) (by omega)
      have bad := x.add (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at bad
      refine ⟨_,?_,bad⟩
      unfold badSupply at t ⊢
      rw [show (n-1)%2 = 0 by omega,zero_mul] at t
      rw [show n/2 = (n-1)/2 by omega,odd,one_mul]
      omega
    by_cases a : 4 ≤ n
    · rw [show n = 4 by omega]
      exact ⟨_,by simp [badSupply]; omega,four⟩
    rw [show n = 2 by omega]
    exact ⟨_,by simp [badSupply],two⟩

theorem failure (hn : 2 ≤ n) (hm : badSupply n k ≤ m + n / 4) : Fails n m k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨t,l,x⟩ := supply (k := k) hn
  exact fun h ↦ x (pull (Nat.card_fin _) (by rw [Nat.card_fin]; omega) h)

theorem counterexample (hn : 2 ≤ n) (hm : badSupply n k ≤ m + n / 4) :
    ∃ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ EF k u Y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := failure hn hm
  unfold Fails Grouped at h
  rw [cover_iff_dr] at h
  simp only [not_forall,exists_prop] at h
  obtain ⟨u,hu,z,dr,fail⟩ := h
  refine ⟨u,hu,z,dr,?_⟩
  rintro ⟨Y,p,po,f⟩
  exact fail ⟨Y,p,po,f.observers⟩

end Ordinary

theorem improved_supply {n k : ℕ} (hn : 2 ≤ n) :
    firstBad n k + n / 4 ≤ badSupply n k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨m,l,x⟩ := Ordinary.supply (k := k) hn
  have bad : ¬ Universal n m k := by
    intro yes
    apply x
    apply cover_iff.mpr
    intro u hu
    obtain ⟨Y,p,po,f⟩ := yes.solve (Nat.card_fin _) (Nat.card_fin _).le hu
    exact ⟨Y,p,po,f.ef.observers⟩
  exact (Nat.add_le_add_right (failure_le bad) _).trans l

/-- The saving applies to every starting population, not only multiples
of four. -/
theorem step_saving {n k a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    firstBad (n+a) k + a / 4 ≤ firstBad n k + badSupply a k := by
  have := firstBad_add (k := k) hn ha
  have := improved_supply (k := k) ha
  omega

/-- At least one out of every two successive two-person extensions is
strictly cheaper than the two-person obstruction. -/
theorem two_step_gap {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    firstBad (n+2) k < firstBad n k + firstBad 2 k ∨
      firstBad (n+2+2) k < firstBad (n+2) k + firstBad 2 k := by
  have := firstBad_add (k := k) hn (show 2 ≤ 4 by decide)
  have := four_upper k
  rw [firstBad_two hk,show n+2+2 = n+4 by omega]
  omega

end FairMany
