module

public import LeanSmallProblems.Erdos677.ShiftPulse

/-!
# 高层相等的有限证书

某素数的最高公共指数为 a，当且仅当两边都命中 p^a 且都避开
p^(a+1)。这里也包含 a = 0。
-/

@[expose] public section
namespace Erdos677.ShiftPeak
open Finset ShiftPulse

variable {n m d p k q a : ℕ}

def agree (n k d p : ℕ) :=
  (lcmInterval n k).factorization p = (lcmInterval (n+d) k).factorization p

def atLevel (n k p a : ℕ) := 0 < cnt n k (p^a) ∧ cnt n k (p^(a+1)) = 0

def pair (n k d p a : ℕ) := atLevel n k p a ∧ atLevel (n+d) k p a

theorem congr (h : n ≡ m [MOD q]) (hq : 0 < q) (k : ℕ) : cnt n k q = cnt m k q := by
  unfold Nat.ModEq at h
  rw [read n _ hq,read m _ hq,h]

theorem high (n : ℕ) (hk : k < q) : cnt n k q ≤ 1 := by
  rw [read _ _ (by omega : 0 < q),Nat.div_eq_of_lt hk]
  split <;> omega

theorem low (n : ℕ) (hq : 0 < q) (hk : q ≤ k) : 0 < cnt n k q := by
  rw [read _ _ hq]
  exact Nat.add_pos_left (Nat.div_pos hk hq) _

theorem hit (hq : 0 < q) :
    0 < cnt n k q ↔ ∃ x ∈ Ioc n (n+k), q ∣ x := by
  rw [cnt,tsub_pos_iff_lt]
  constructor
  · intro h
    refine ⟨q*(n/q+1),mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_right _ _⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp h
  · rintro ⟨x,hx,t,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    rw [mul_comm] at h₁ h₂
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hq).mpr h₁)
      ((Nat.le_div_iff_mul_le hq).mpr h₂)

theorem exponent (hp : p.Prime) (hk : 0 < k) (n a : ℕ) :
    0 < cnt n k (p^a) ↔ a ≤ (lcmInterval n k).factorization p := by
  by_cases ha : a = 0
  · rw [ha,pow_zero]
    exact iff_of_true (low _ one_pos hk) (Nat.zero_le _)
  rw [hit (pow_pos hp.pos _),← hp.pow_dvd_iff_le_factorization (lcmInterval_pos n k).ne']
  constructor
  · rintro ⟨x,hx,hd⟩
    exact hd.trans (dvd_lcmInterval (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)
  · exact exists_pow_dvd_of_pow_dvd_lcmInterval hp (by omega)

theorem level (hp : p.Prime) (hk : 0 < k) :
    atLevel n k p a ↔ (lcmInterval n k).factorization p = a := by
  unfold atLevel
  have := exponent hp hk n a
  have := exponent hp hk n (a+1)
  omega

theorem witness (hp : p.Prime) (hk : 0 < k) :
    agree n k d p ↔ ∃ a, pair n k d p a := by
  simp only [agree,pair,level hp hk]
  exact ⟨fun h => ⟨_,rfl,h.symm⟩,fun ⟨_,h₁,h₂⟩ => h₁.trans h₂.symm⟩

theorem replace (hp : p.Prime) (h : pair n k d p a) (he : m ≡ n [MOD p ^ (a + 1)]) :
    pair m k d p a := by
  have ht (x y : ℕ) (hh : x ≡ y [MOD p^(a+1)]) :
      atLevel x k p a ↔ atLevel y k p a := by
    rw [atLevel,atLevel,congr hh (pow_pos hp.pos _),
      congr (hh.of_dvd (pow_dvd_pow p (Nat.le_succ a))) (pow_pos hp.pos _)]
  exact ⟨(ht _ _ he).mpr h.1,(ht _ _ (he.add_right _)).mpr h.2⟩

theorem balance (hp : p.Prime) (hk : 0 < k) (ht : k < p ^ a) (h : agree n k d p) :
    cnt n k (p^a) = cnt (n+d) k (p^a) := by
  have := high n ht
  have := high (n+d) ht
  have he := (exponent hp hk n a).trans (h ▸ (exponent hp hk (n+d) a).symm :
    a ≤ (lcmInterval n k).factorization p ↔ 0 < cnt (n+d) k (p^a))
  omega

end Erdos677.ShiftPeak
