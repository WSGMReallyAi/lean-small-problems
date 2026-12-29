module

public import LeanSmallProblems.Erdos677.RelayExact

/-!
# 任意有限匹配要求下共同整数的逐素数谱

若不匹配，只需一边恰在给定层停下。若匹配，两边都要停下。
超过基本层时可直接安排跨段距离，基本层则由两个空隙是否有交决定。
-/

@[expose] public section
namespace Erdos677.RelaySpectrum
open Finset ShiftPeak ShiftPulse RelayDepth RelayPeak

variable {n k d p e q : ℕ}

def gap (k d q : ℕ) := d % q + k < q ∨ k < d % q

lemma miss (h : k < q) : cnt n k q = 0 ↔ n % q + k < q := by
  rw [read _ _ (by omega : 0 < q),Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  split <;> omega

theorem gaps (h : k < q) :
    (∃ n, cnt n k q = 0 ∧ cnt (n + d) k q = 0) ↔ gap k d q := by
  have hq : 0 < q := by omega
  have hd := Nat.mod_lt d hq
  simp only [miss h]
  constructor
  · rintro ⟨n,h₁,h₂⟩
    rw [Nat.add_mod] at h₂
    unfold gap
    by_contra! hh
    rw [Nat.mod_eq_of_lt (by omega : n % q + d % q < q)] at h₂
    omega
  rintro (hh|hh)
  · exact ⟨0,by simpa using h,by simpa using hh⟩
  refine ⟨q - d % q,?_,?_⟩
  · rw [Nat.mod_eq_of_lt (by omega : q - d % q < q)]; omega
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : q - d % q < q),
    Nat.sub_add_cancel hd.le,Nat.mod_self]
  omega

def extra (k d p e : ℕ) :=
  (p = 2 → e < (cross k d).factorization p) ∧
  (e = Nat.log p k → gap k d (p ^ (e + 1)))

theorem need (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d) (h : pair n k d p e) :
    extra k d p e := by
  constructor
  · rintro rfl
    rw [← (level hp hk).mp h.1]
    exact binary hk hd ((witness hp hk).mpr ⟨_,h⟩)
  intro he
  exact (gaps (by rw [he]; exact Nat.lt_pow_succ_log_self hp.one_lt k)).mp
    ⟨n,h.1.2,h.2.2⟩

theorem place (hp : p.Prime) (hk : 0 < k) (hd : k ≤ d)
    (hl : Nat.log p k ≤ e) (hu : e ≤ (cross k d).factorization p)
    (P : Prop) (hs : P → extra k d p e) :
    ∃ n, atLevel n k p e ∧ 0 < cnt (n + d) k (p ^ e) ∧
      (P → cnt (n + d) k (p ^ (e + 1)) = 0) := by
  by_cases he : e = Nat.log p k
  · have ht : p ^ e ≤ k := Nat.pow_le_of_le_log hk.ne' he.le
    have hq : k < p ^ (e + 1) := by rw [he]; exact Nat.lt_pow_succ_log_self hp.one_lt k
    by_cases hh : P
    · obtain ⟨n,h₁,h₂⟩ := (gaps hq).mpr ((hs hh).2 he)
      exact ⟨n,⟨low _ (pow_pos hp.pos _) ht,h₁⟩,low _ (pow_pos hp.pos _) ht,fun _ => h₂⟩
    exact ⟨0,⟨low _ (pow_pos hp.pos _) ht,ShiftChoice.before (by omega)⟩,
      low _ (pow_pos hp.pos _) ht,fun h => (hh h).elim⟩
  have ht := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
    (Nat.pow_le_pow_right hp.pos (show Nat.log p k + 1 ≤ e by omega))
  by_cases h : p = 2 → e < (cross k d).factorization p
  · obtain ⟨n,h₁,h₂,h₃⟩ := middle hp hk hd ht hu h
    exact ⟨n,h₁,h₂,fun _ => h₃⟩
  have hn : ¬P := fun hi => h (hs hi).1
  push Not at h
  obtain ⟨rfl,_⟩ := h
  obtain ⟨n,h₁,h₂⟩ := align hp hk hd (show 0 < e by omega) hu
  by_cases hh : cnt n k (2 ^ (e + 1)) = 0
  · exact ⟨n,⟨h₁,hh⟩,h₂,fun h => (hn h).elim⟩
  refine ⟨n + 2 ^ e,RelayHigh.flip ht (by omega),?_,fun h => (hn h).elim⟩
  rw [add_right_comm,ShiftPeak.congr (show n + d + 2 ^ e ≡ n + d [MOD 2 ^ e] by
    simp [Nat.ModEq]) (by positivity) k]
  exact h₂

end Erdos677.RelaySpectrum
