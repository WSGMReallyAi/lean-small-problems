module

public import LeanSmallProblems.Erdos677.RelaySpectrum
public import LeanSmallProblems.Erdos677.RelayFlank

/-!
# 固定间距后的最大公因数全谱

给定任意有限素数匹配要求，准确判定最大公因数 G 能否实现。
实现时可额外指定早段与全部跨段距离的公因数也恰为 G。
-/

@[expose] public section
namespace Erdos677.RelayRange
open Finset ShiftPeak ShiftPulse RelayDepth RelaySpectrum RelayFlank

variable {n k d p e G H : ℕ} {S : Finset ℕ}

def common (n k d : ℕ) := (lcmInterval n k).gcd (lcmInterval (n + d) k)
def fits (k d G : ℕ) (S : Finset ℕ) :=
  Nat.lcmUpto k ∣ G ∧ G ∣ cross k d ∧ ∀ p ∈ S, extra k d p (G.factorization p)

theorem mandatory (hk : 0 < k) (hd : k ≤ d) (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, agree n k d p) : fits k d (common n k d) S := by
  refine ⟨Nat.dvd_gcd (Signal.base_dvd _ _) (Signal.base_dvd _ _),shared hk hd _,?_⟩
  intro p hp
  apply need (n := n) (hS p hp) hk hd
  rw [pair,level (hS p hp) hk,level (hS p hp) hk,common,
    Nat.factorization_gcd (lcmInterval_pos _ _).ne' (lcmInterval_pos _ _).ne',
    Finsupp.inf_apply]
  have he := ha p hp
  unfold agree at he
  omega

theorem cylinder (hk : 0 < k) (hd : k ≤ d) (hg : 0 < G) (hf : fits k d G S)
    (hp : p.Prime) :
    ∃ x a : ℕ, ∀ y, y ≡ x [MOD p ^ a] →
      (lcmInterval y k).factorization p = G.factorization p ∧
      G.factorization p ≤ (lcmInterval (y + d) k).factorization p ∧
      (p ∈ S → agree y k d p) := by
  have hl := (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_pos _).ne' hg.ne').mpr
    hf.1 p hp
  rw [Nat.factorization_lcmUpto k hp] at hl
  have hc : 0 < cross k d := lcmInterval_pos _ _
  have hu := (Nat.factorization_prime_le_iff_dvd hg.ne' hc.ne').mpr hf.2.1 p hp
  obtain ⟨x,hx,hy,hs⟩ := place hp hk hd hl hu (p ∈ S) (hf.2.2 p)
  refine ⟨x,G.factorization p + 1,?_⟩
  intro y he
  have hv (u v : ℕ) (h : u ≡ v [MOD p ^ (G.factorization p + 1)]) :
      atLevel u k p (G.factorization p) ↔ atLevel v k p (G.factorization p) := by
    rw [atLevel,atLevel,ShiftPeak.congr h (pow_pos hp.pos _) k,ShiftPeak.congr
      (h.of_dvd (pow_dvd_pow p (Nat.le_succ _))) (pow_pos hp.pos _) k]
  have hh := (level hp hk).mp ((hv _ _ he).mpr hx)
  refine ⟨hh,(exponent hp hk _ _).mp ?_,fun h => ?_⟩
  · rwa [ShiftPeak.congr ((he.add_right d).of_dvd
      (pow_dvd_pow p (Nat.le_succ _))) (pow_pos hp.pos _) k]
  exact hh.trans ((level hp hk).mp ((hv _ _ (he.add_right _)).mpr ⟨hy,hs h⟩)).symm

theorem realize (hk : 0 < k) (hd : k ≤ d) (hg : 0 < G) (hS : ∀ p ∈ S, Nat.Prime p)
    (hf : fits k d G S) (H : ℕ) :
    ∃ n, H ≤ n ∧ common n k d = G ∧ retained n k d = G ∧ ∀ p ∈ S, agree n k d p := by
  have hc : 0 < cross k d := lcmInterval_pos _ _
  let U := S ∪ (cross k d).primeFactors
  have hp (p : ℕ) (h : p ∈ U) : Nat.Prime p :=
    (mem_union.mp h).elim (hS p) Nat.prime_of_mem_primeFactors
  obtain ⟨n,hn,h⟩ := ShiftGlue.lift hp (fun p y =>
    (lcmInterval y k).factorization p = G.factorization p ∧
    G.factorization p ≤ (lcmInterval (y + d) k).factorization p ∧
    (p ∈ S → agree y k d p)) (fun p hu => cylinder hk hd hg hf (hp p hu)) H
  have huv (p : ℕ) (h₁ : Nat.Prime p) (h₂ : p ∣ cross k d) : p ∈ U :=
    mem_union_right _ (Nat.mem_primeFactors.mpr ⟨h₁,h₂,hc.ne'⟩)
  have hl : G ∣ common n k d := by
    rw [← Nat.factorization_prime_le_iff_dvd hg.ne'
      (show 0 < common n k d from Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)).ne']
    intro p hp
    by_cases h₂ : p ∣ G
    · obtain ⟨ha,hb,_⟩ := h p (huv p hp (h₂.trans hf.2.1))
      rw [common,Nat.factorization_gcd (lcmInterval_pos _ _).ne'
        (lcmInterval_pos _ _).ne',Finsupp.inf_apply,ha]
      exact le_min le_rfl hb
    rw [Nat.factorization_eq_zero_of_not_dvd h₂]
    exact Nat.zero_le _
  have hm : common n k d ∣ retained n k d :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (shared hk hd _)
  have hu : retained n k d ∣ G := by
    rw [← Nat.factorization_prime_le_iff_dvd
      (show 0 < retained n k d from Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)).ne' hg.ne']
    intro p hp
    by_cases h₂ : p ∣ cross k d
    · rw [retained,Nat.factorization_gcd (lcmInterval_pos _ _).ne' hc.ne',
        Finsupp.inf_apply,(h p (huv p hp h₂)).1]
      exact min_le_left _ _
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ retained n k d from
      fun ht => h₂ (ht.trans (Nat.gcd_dvd_right _ _)))]
    exact Nat.zero_le _
  exact ⟨n,hn,Nat.dvd_antisymm (hm.trans hu) hl,Nat.dvd_antisymm hu (hl.trans hm),
    fun p hp => (h p (mem_union_left _ hp)).2.2 hp⟩

theorem spectrum (hk : 0 < k) (hd : k ≤ d) (hg : 0 < G) (hS : ∀ p ∈ S, Nat.Prime p)
    (H : ℕ) : (∃ n, H ≤ n ∧ common n k d = G ∧ ∀ p ∈ S, agree n k d p) ↔ fits k d G S := by
  constructor
  · rintro ⟨n,_,rfl,h⟩
    exact mandatory hk hd hS h
  intro hf
  obtain ⟨n,hn,he,_,ha⟩ := realize hk hd hg hS hf H
  exact ⟨n,hn,he,ha⟩

theorem interval (hk : 0 < k) (hd : k ≤ d) (hg : 0 < G) (H : ℕ) :
    (∃ n, H ≤ n ∧ common n k d = G) ↔ Nat.lcmUpto k ∣ G ∧ G ∣ cross k d := by
  simpa [fits] using spectrum hk hd hg (S := ∅) (by simp) H

end Erdos677.RelayRange
