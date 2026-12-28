module

public import LeanSmallProblems.Erdos677.ShiftTree
public import LeanSmallProblems.Erdos677.ShiftPeak

/-!
# 从第一个必须相等的高层反向消去损耗层

safe 是保留所有高层相等以后，奇素数在损耗比中可用的准确指数上限。
它由 k,d 及幂层决定。遇到 full 就向下递归，否则可以任取此前的读数。
-/

@[expose] public section
namespace Erdos677.ShiftBack
open Finset ShiftPulse ShiftFiber ShiftLift ShiftTree ShiftPeak

variable {n k d p N : ℕ} {z : ℤ}

local instance (a b q r : ℕ) : Decidable (full a b q r) := by unfold full; infer_instance

def safe (k d p : ℕ) : ℕ → ℕ
  | 0 => 0
  | N+1 => if full k d (p ^ (N + 1)) p then safe k d p N else cap k d p (N+1)

theorem last (hp : p.Prime) (ho : Odd p) (N : ℕ) :
    (∃ n, score n k d p N = z ∧ diff n k d (p ^ (N + 1)) = 0) ↔
    |z| ≤ safe k d p N := by
  have h₀ := hp.pos
  induction N with
  | zero =>
    constructor
    · rintro ⟨n,hn,_⟩
      rw [← hn]
      simp [score,safe]
    · intro h
      obtain ⟨n,_,hn⟩ := zeros k d 1 ho
      have : z = 0 := by simpa [safe] using h
      exact ⟨n,by simp [score,this],hn⟩
  | succ N ih =>
    rw [safe]
    have hv (n : ℕ) (h : can n k d (p ^ (N + 1)) p 0) :
        ∃ m, score m k d p (N+1) = score n k d p (N+1) ∧ diff m k d (p ^ (N + 1 + 1)) = 0 := by
      obtain ⟨t,_,ht⟩ := h
      refine ⟨n+t*p ^ (N + 1),transfer h₀ (by simp [Nat.ModEq]) _ _,?_⟩
      rwa [pow_succ]
    split
    · rename_i hf
      refine Iff.trans ?_ ih
      have he (n : ℕ) (h : diff n k d (p ^ (N + 1)) = 0) :
          score n k d p (N+1) = score n k d p N := by
        rw [score,score,sum_Ioc_succ_top (Nat.zero_le _),h,add_zero]
      constructor
      · rintro ⟨n,hn,ht⟩
        have hc : can n k d (p ^ (N + 1)) p 0 :=
          ⟨0,mem_range.mpr h₀,by simpa [pow_succ] using ht⟩
        have hs := ((criterion ho (pow_pos h₀ _)).mp hc).resolve_left (not_not.mpr hf)
        exact ⟨n,(he n hs).symm.trans hn,hs⟩
      · rintro ⟨n,hn,ht⟩
        obtain ⟨m,hm,hs⟩ := hv n (quiet ho (pow_pos h₀ _) ht)
        exact ⟨m,hm.trans ((he n ht).trans hn),hs⟩
    · rename_i hf
      refine ⟨fun ⟨n,hn,_⟩ => hn ▸ bound k d n _ h₀,fun h => ?_⟩
      obtain ⟨n,hn⟩ := fill k d (N+1) hp.two_le ho h
      obtain ⟨m,hm,hs⟩ := hv n ((criterion ho (pow_pos h₀ _)).mpr (Or.inl hf))
      exact ⟨m,hm.trans hn,hs⟩

theorem avoid (hp : p.Prime) (ho : Odd p) (ht : k < p ^ N) (n d : ℕ) :
    ∃ m, m ≡ n [MOD p ^ N] ∧ cnt m k (p ^ (N + 1)) = 0 ∧ cnt (m + d) k (p ^ (N + 1)) = 0 := by
  have h₀ := hp.pos
  have h₁ := high n ht
  have h₂ := high (n + d) ht
  have h₃ := counts n k h₀ (pow_pos h₀ N)
  have h₄ := counts (n + d) k h₀ (pow_pos h₀ N)
  have h₅ : 2 < p := by
    have := hp.two_le
    obtain ⟨s,hs⟩ := ho
    omega
  by_contra! hb
  have hs : (∑ _t ∈ range p, (1 : ℕ)) ≤
      (∑ t ∈ range p, cnt (n+t*p ^ N) k (p ^ N*p)) +
        ∑ t ∈ range p, cnt (n + d+t*p ^ N) k (p ^ N*p) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have hh := hb (n+t*p ^ N) (by simp [Nat.ModEq])
    rw [add_right_comm n d]
    rw [pow_succ] at hh
    omega
  rw [h₃,h₄] at hs
  simp at hs
  omega

theorem extend (hp : p.Prime) (ho : Odd p) (hl : p ^ N ≤ k) (ht : k < p ^ (N + 1))
    (he : diff n k d (p ^ (N + 1)) = 0) :
    ∃ m a, pair m k d p a ∧ m ≡ n [MOD p ^ (N + 1)] := by
  have h₀ := hp.pos
  unfold diff at he
  by_cases h : cnt n k (p ^ (N + 1)) = 0
  · exact ⟨n,N,⟨⟨low _ (pow_pos h₀ _) hl,h⟩,low _ (pow_pos h₀ _) hl,by omega⟩,Nat.ModEq.refl _⟩
  obtain ⟨m,hm,h₁,h₂⟩ := avoid hp ho ht n d
  have := ShiftPeak.congr hm (pow_pos h₀ _) k
  have := ShiftPeak.congr (hm.add_right d) (pow_pos h₀ _) k
  exact ⟨m,N+1,⟨⟨by omega,h₁⟩,by omega,h₂⟩,hm⟩

theorem image (hp : p.Prime) (ho : Odd p) (hl : p ^ N ≤ k) (ht : k < p ^ (N + 1)) :
    (∃ n, score n k d p N = z ∧ agree n k d p) ↔ |z| ≤ safe k d p N := by
  have hk := lt_of_lt_of_le (pow_pos hp.pos _) hl
  rw [← last hp ho]
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨n,hn,by rw [diff,balance hp hk ht he,sub_self]⟩
  · rintro ⟨n,hn,he⟩
    obtain ⟨m,a,ha,hm⟩ := extend hp ho hl ht he
    exact ⟨m,(transfer hp.pos (hm.of_dvd (pow_dvd_pow p (Nat.le_succ N))) _ _).trans hn,
      (witness hp hk).mpr ⟨a,ha⟩⟩

end Erdos677.ShiftBack
