module

public import LeanSmallProblems.Erdos677.RelayPeak

/-!
# 整张匹配表的最小传递模数

所有最高共同指数可同时达到。若表非空，必须对名单中每个素数
多读一层，才能在所有起点上把投影可能性还原为真实匹配。
-/

@[expose] public section
namespace Erdos677.RelayExact
open Finset ShiftPeak FoldClass RelayHigh RelayMod RelayPeak

variable {n k d p e M H : ℕ} {S : Finset ℕ}

def available (k d : ℕ) (S : Finset ℕ) := ∀ p ∈ S, ∃ n, agree n k d p
def modulus (k d : ℕ) (S : Finset ℕ) := ∏ p ∈ S, p ^ (peak k d p + 1)
def exactAt (k d M : ℕ) (S : Finset ℕ) (H : ℕ) :=
  ∀ n, possible n k d M S H ↔ ∀ p ∈ S, agree n k d p

theorem maxima (hk : 0 < k) (hd : k ≤ d) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : available k d S) (H : ℕ) :
    ∃ n, H ≤ n ∧ ∀ p ∈ S, pair n k d p (peak k d p) := by
  apply ShiftGlue.lift hS
  intro p hp
  obtain ⟨m,hm⟩ := attain (hS p hp) hk hd (ha p hp)
  exact ⟨m,peak k d p + 1,fun _ h => ShiftPeak.replace (hS p hp) hm h⟩

theorem enough (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (he : peak k d p < e)
    (hr : reachable n k d p (p ^ e)) : agree n k d p := by
  obtain ⟨m,hm,ha⟩ := hr
  have hv := bound hp hk hd ha
  have h₁ := read_cap hp hk hm
  have h₂ := read_cap hp hk (hm.add_right d)
  unfold agree at *
  omega

theorem miss (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (ha : ∃ n, agree n k d p)
    (he : e ≤ peak k d p) :
    ∃ x, ∀ n, n ≡ x [MOD p ^ (peak k d p + 1)] →
      reachable n k d p (p ^ e) ∧ ¬ agree n k d p := by
  obtain ⟨m,hm⟩ := attain hp hk hd ha
  obtain ⟨x,hx,hh⟩ := exceed hp hk hm.1
  refine ⟨x,fun n hn => ⟨⟨m,?_,(witness hp hk).mpr ⟨_,hm⟩⟩,?_⟩⟩
  · exact (hx.symm.of_dvd (pow_dvd_pow p he)).trans
      (hn.symm.of_dvd (pow_dvd_pow p (by omega)))
  intro h
  have := read_cap hp hk hn
  have := bound hp hk hd h
  omega

theorem false_hit (hk : 0 < k) (hd : k ≤ d) (hM : 0 < M)
    (hS : ∀ q ∈ S, Nat.Prime q) (ha : available k d S)
    (hp : p ∈ S) (he : M.factorization p ≤ peak k d p) (H B : ℕ) :
    ∃ n, B ≤ n ∧ possible n k d M S H ∧ ¬agree n k d p := by
  have hh (q : ℕ) (hq : q ∈ S) : ∃ x a : ℕ, ∀ y, y ≡ x [MOD q ^ a] →
      reachable y k d q (q ^ M.factorization q) ∧ (q = p → ¬ agree y k d p) := by
    by_cases ht : q = p
    · subst q
      obtain ⟨x,hx⟩ := miss (hS p hp) hk hd (ha p hp) he
      exact ⟨x,_,fun y hy => ⟨(hx y hy).1,fun _ => (hx y hy).2⟩⟩
    obtain ⟨x,hx⟩ := ha q hq
    obtain ⟨a,hu⟩ := ShiftGlue.box (hS q hq) hk x hx
    exact ⟨x,a,fun y hy => ⟨⟨y,Nat.ModEq.refl _,(hu y hy).1⟩,fun h => (ht h).elim⟩⟩
  obtain ⟨n,hn,h⟩ := ShiftGlue.lift hS (fun q y =>
    reachable y k d q (q ^ M.factorization q) ∧ (q = p → ¬ agree y k d p)) hh B
  exact ⟨n,hn,(joint hk hM hS H).mpr (fun q hq => (h q hq).1),(h p hp).2 rfl⟩

theorem least (hk : 0 < k) (hd : k ≤ d) (hM : 0 < M)
    (hS : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    exactAt k d M S H ↔ ¬ available k d S ∨ modulus k d S ∣ M := by
  constructor
  · intro h
    by_cases ha : available k d S
    · right
      unfold modulus
      apply prod_dvd_of_isRelPrime (fun p hp q hq hn => Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes _ _ (hS p hp) (hS q hq) hn))
      intro p hp
      rw [(hS p hp).pow_dvd_iff_le_factorization hM.ne']
      by_contra! he
      obtain ⟨n,_,hn,hb⟩ := false_hit hk hd hM hS ha hp (by omega) H 0
      exact hb ((h n).mp hn p hp)
    exact .inl ha
  intro h n
  rw [joint hk hM hS]
  refine ⟨fun hr p hp => ?_,fun he p hp => ⟨n,Nat.ModEq.refl _,he p hp⟩⟩
  have ha : available k d S := by
    intro q hq
    obtain ⟨y,_,hy⟩ := hr q hq
    exact ⟨y,hy⟩
  apply enough (hS p hp) hk hd _ (hr p hp)
  apply ((hS p hp).pow_dvd_iff_le_factorization hM.ne').mp
  exact (dvd_prod_of_mem (fun q => q ^ (peak k d q + 1)) hp).trans
    (h.resolve_left (not_not.mpr ha))

end Erdos677.RelayExact
