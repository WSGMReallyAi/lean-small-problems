module

public import LeanSmallProblems.Erdos677.FoldClass

/-!
# 固定高位模数时，两段最高幂能否匹配

当模数 p^e 已超过段长，奇素数只看截到 e 层的最高指数。
二进制还能多看一层，因为两段唯一的命中不能同时避开两个不同的禁用位。
-/

@[expose] public section
namespace Erdos677.RelayHigh
open ShiftPeak ShiftPulse FoldClass

variable {n m p k d e q s : ℕ}

def clipped (n k d p e : ℕ) :=
  min e ((lcmInterval n k).factorization p) =
    min e ((lcmInterval (n + d) k).factorization p)

theorem read_cap (hp : p.Prime) (hk : 0 < k) (h : m ≡ n [MOD p ^ e]) :
    min e ((lcmInterval m k).factorization p) =
    min e ((lcmInterval n k).factorization p) := by
  have hv (i : ℕ) (hi : i ≤ e) : i ≤ (lcmInterval m k).factorization p ↔
      i ≤ (lcmInterval n k).factorization p := by
    rw [← exponent hp hk,← exponent hp hk,
      ShiftPeak.congr (h.of_dvd (pow_dvd_pow p hi)) (pow_pos hp.pos _) k]
  have h₁ := hv (min e ((lcmInterval m k).factorization p)) (min_le_left _ _)
  have h₂ := hv (min e ((lcmInterval n k).factorization p)) (min_le_left _ _)
  omega

theorem necessary (hp : p.Prime) (hk : 0 < k)
    (h : reachable n k d p (p ^ e)) : clipped n k d p e := by
  obtain ⟨a,ha,he⟩ := h
  unfold clipped
  rw [← read_cap hp hk ha,← read_cap hp hk (ha.add_right d),show
    (lcmInterval a k).factorization p = (lcmInterval (a + d) k).factorization p from he]

theorem odd_high (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (ht : k < p ^ e) :
    reachable n k d p (p ^ e) ↔ clipped n k d p e := by
  refine ⟨necessary hp hk,fun h => ?_⟩
  unfold clipped at h
  by_cases ha : agree n k d p
  · exact ⟨n,Nat.ModEq.refl _,ha⟩
  unfold agree at ha
  obtain ⟨m,hm,h₁,h₂⟩ := ShiftBack.avoid hp ho ht n d
  refine ⟨m,hm,(witness hp hk).mpr ⟨e,⟨?_,h₁⟩,?_,h₂⟩⟩
  · rw [ShiftPeak.congr hm (pow_pos hp.pos _) k,exponent hp hk]
    omega
  · rw [ShiftPeak.congr (hm.add_right d) (pow_pos hp.pos _) k,exponent hp hk]
    omega

lemma dichotomy (h : m ≡ n [MOD q]) :
    m ≡ n [MOD 2 * q] ∨ m ≡ n + q [MOD 2 * q] := by
  rw [Nat.modEq_iff_dvd] at h
  obtain ⟨a,ha⟩ := h
  rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd]
  push_cast
  rcases Int.even_or_odd a with ⟨u,hu⟩|⟨u,hu⟩
  · left
    exact ⟨u,by rw [ha,hu]; ring⟩
  · right
    exact ⟨u + 1,by rw [show (n : ℤ) + q - m = n - (m : ℤ) + q by ring,ha,hu]; ring⟩

lemma next (h : m ≡ n [MOD q]) (hq : 0 < q)
    (hl : cnt m k q = cnt (m + d) k q)
    (hh : cnt m k (2 * q) = cnt (m + d) k (2 * q)) :
    cnt n k (2 * q) = cnt (n + d) k (2 * q) := by
  rcases dichotomy h with h₁|h₁
  · rwa [ShiftPeak.congr h₁ (by omega) k,ShiftPeak.congr (h₁.add_right d) (by omega) k] at hh
  rw [ShiftPeak.congr h (by omega) k,ShiftPeak.congr (h.add_right d) (by omega) k] at hl
  rw [ShiftPeak.congr h₁ (by omega) k,ShiftPeak.congr (h₁.add_right d) (by omega) k,
    add_right_comm n q d] at hh
  have := ShiftEven.half n k hq
  have := ShiftEven.half (n + d) k hq
  omega

lemma flip (ht : k < 2 ^ e) (hc : 0 < cnt n k (2 ^ (e + 1))) :
    atLevel (n + 2 ^ e) k 2 e := by
  have hq : 0 < 2 ^ e := by positivity
  have hv := ShiftEven.half n k hq
  have := high n ht
  have he : n + 2 ^ e ≡ n [MOD 2 ^ e] := by simp [Nat.ModEq]
  rw [pow_succ',mul_comm 2] at hc
  rw [mul_comm 2] at hv
  rw [atLevel,pow_succ,ShiftPeak.congr he hq k]
  omega

theorem binary_high (hk : 0 < k) (ht : k < 2 ^ e) :
    reachable n k d 2 (2 ^ e) ↔ clipped n k d 2 (e + 1) := by
  constructor
  · intro h
    have hh := necessary Nat.prime_two hk h
    obtain ⟨m,hm,he⟩ := h
    have ht' : k < 2 ^ (e + 1) := by rw [pow_succ]; omega
    have h₁ := balance Nat.prime_two hk ht he
    have h₂ := balance Nat.prime_two hk ht' he
    rw [pow_succ'] at h₂
    have h₃ := next hm (by positivity) h₁ h₂
    rw [← pow_succ'] at h₃
    have := exponent Nat.prime_two hk n (e + 1)
    have := exponent Nat.prime_two hk (n + d) (e + 1)
    unfold clipped at *
    omega
  · intro h
    by_cases ha : agree n k d 2
    · exact ⟨n,Nat.ModEq.refl _,ha⟩
    unfold clipped at h
    unfold agree at ha
    have h₁ := (exponent Nat.prime_two hk n (e + 1)).mpr (by omega)
    have h₂ := (exponent Nat.prime_two hk (n + d) (e + 1)).mpr (by omega)
    refine ⟨n + 2 ^ e,by simp [Nat.ModEq],(witness Nat.prime_two hk).mpr
      ⟨e,flip ht h₁,?_⟩⟩
    rw [add_right_comm]
    exact flip ht h₂

def criterion (n k d s p e : ℕ) :=
  if e ≤ Nat.log p k then ready n k d s p e
  else clipped n k d p (if p = 2 then e + 1 else e)

theorem local_iff (hp : p.Prime) (hk : 0 < k) (hs : folded k d s) :
    reachable n k d p (p ^ e) ↔ criterion n k d s p e := by
  unfold criterion
  split
  · rename_i hl
    unfold ready
    split
    · subst p; exact binary hk (pow_dvd_pow 2 hl) hs
    · rename_i hn
      exact odd hp (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hn)) hk hl
  · rename_i h
    have ht := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
      (Nat.pow_le_pow_right hp.pos (show Nat.log p k + 1 ≤ e by omega))
    split
    · subst p; exact binary_high hk ht
    · rename_i hn
      exact odd_high hp (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hn)) hk ht

end Erdos677.RelayHigh
