module

public import LeanSmallProblems.Erdos677.BandSize

/-!
# 真实区间先共同通过若干层后的两项判据
-/

@[expose] public section
namespace Erdos677.BandRaise
open Finset BandCore BandSize EscapeClock

variable {k r x a H p e : ℕ} {S : Finset ℕ}

def initial (k x r y : ℕ) :=
  ∀ p e : ℕ, p.Prime → e ≤ Nat.log p k + r →
    p ^ e ∣ lcmInterval x k → p ^ e ∣ lcmInterval y k

lemma remaining (hp : p.Prime) (he : Nat.log p k + r < e) :
    2 ^ r * (k + 1) ≤ p ^ e := by
  have hu := Nat.lt_pow_succ_log_self hp.one_lt k
  have hl := Nat.pow_le_pow_left hp.two_le r
  change k + 1 ≤ p ^ (Nat.log p k + 1) at hu
  apply (Nat.mul_le_mul hl hu).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem pair (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H)
    (hs : ∀ y ∈ S, initial k x r y) (hH : k + H ≤ 2 ^ r * (k + 1)) :
    ∃ D ⊆ visible x k, D.card ≤ 2 ∧
      ∀ y ∈ S, (∀ q ∈ D, q ∣ lcmInterval y k) ↔ lcmInterval x k ∣ lcmInterval y k := by
  have hq (q) (h : q ∈ visible x k) : k + H ≤ q ∨ ∀ y ∈ S, first y q ≤ k := by
    obtain ⟨hp,hd⟩ := mem_visible.mp h
    obtain ⟨p,e,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    rcases lt_or_ge (Nat.log p k + r) e with he | he
    · exact Or.inl (hH.trans (remaining hr he))
    exact Or.inr fun y hy => (arrival hp).mpr (hs y hy p e hr he hd)
  obtain ⟨D,hd,he,hn⟩ := two hS hq
  refine ⟨D,hd,hn,?_⟩
  intro y hy
  rw [← coverage,← he y hy]
  exact forall_congr' fun q => forall_congr' fun hu =>
    (arrival (mem_visible.mp (hd hu)).1).symm

theorem collision (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H)
    (hs : ∀ y ∈ S, initial k x r y) (hH : k + H ≤ 2 ^ r * (k + 1))
    (hb : ∀ y ∈ S, lcmInterval y k < 2 * lcmInterval x k) :
    ∃ D ⊆ visible x k, D.card ≤ 2 ∧
      ∀ y ∈ S, (∀ q ∈ D, q ∣ lcmInterval y k) ↔ lcmInterval x k = lcmInterval y k := by
  obtain ⟨D,hd,hn,he⟩ := pair hS hs hH
  refine ⟨D,hd,hn,?_⟩
  intro y hy
  rw [he y hy]
  exact ⟨fun hu => (Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' hu
    (hb y hy)).symm,dvd_of_eq⟩

end Erdos677.BandRaise
