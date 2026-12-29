module

public import LeanSmallProblems.Erdos677.RelayHigh

/-!
# 两张起点余数表何时有交

从各素数延伸到一个真实起点。模数可有名单以外的素因子，名单中也可
有未传递任何数位的素数。匹配一侧只有高度下界。
-/

@[expose] public section
namespace Erdos677.RelayMod
open Finset ShiftPeak FoldClass RelayHigh

variable {n m k d p e M s : ℕ} {S : Finset ℕ}

def possible (n k d M : ℕ) (S : Finset ℕ) (H : ℕ) :=
  ∃ y, H ≤ y ∧ y ≡ n [MOD M] ∧ ∀ p ∈ S, agree y k d p

theorem collect (hM : 0 < M)
    (h : ∀ p ∈ M.primeFactors, m ≡ n [MOD p ^ M.factorization p]) :
    m ≡ n [MOD M] := by
  have up (a b : ℕ) (hab : a ≤ b)
      (hh : ∀ p ∈ M.primeFactors, a ≡ b [MOD p ^ M.factorization p]) : a ≡ b [MOD M] := by
    rw [Nat.modEq_iff_dvd' hab,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p i hp hi
    by_cases he : i = 0
    · simp [he]
    have hd : p ∣ M := (dvd_pow_self p he).trans hi
    have ht := hh p (Nat.mem_primeFactors.mpr ⟨hp,hd,hM.ne'⟩)
    exact (Nat.modEq_iff_dvd' hab).mp
      (ht.of_dvd (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hM.ne').mp hi)))
  rcases le_total m n with he|he
  · exact up m n he h
  · exact (up n m he (fun p hp => (h p hp).symm)).symm

theorem joint (hk : 0 < k) (hM : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    possible n k d M S H ↔ ∀ p ∈ S, reachable n k d p (p ^ M.factorization p) := by
  constructor
  · rintro ⟨m,_,hm,he⟩ p hp
    exact ⟨m,hm.of_dvd (Nat.ordProj_dvd M p),he p hp⟩
  intro h
  have hs : ∀ p ∈ S ∪ M.primeFactors, Nat.Prime p := by
    intro p hp
    exact (mem_union.mp hp).elim (hS p) Nat.prime_of_mem_primeFactors
  have hl : ∀ p ∈ S ∪ M.primeFactors, ∃ x a : ℕ, ∀ y, y ≡ x [MOD p ^ a] →
      y ≡ n [MOD p ^ M.factorization p] ∧ (p ∈ S → agree y k d p) := by
    intro p hp
    by_cases h₁ : p ∈ S
    · obtain ⟨x,hx,he⟩ := h p h₁
      obtain ⟨a,ha⟩ := ShiftGlue.box (hs p hp) hk x he
      refine ⟨x,a + M.factorization p,fun y hy => ⟨?_,fun _ => ?_⟩⟩
      · exact (hy.of_dvd (pow_dvd_pow _ (Nat.le_add_left _ _))).trans hx
      · exact (ha y (hy.of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _)))).1
    exact ⟨n,M.factorization p,fun _ hy => ⟨hy,fun he => (h₁ he).elim⟩⟩
  obtain ⟨y,hy,hv⟩ := ShiftGlue.lift hs (fun p y => y ≡ n [MOD p ^ M.factorization p] ∧
    (p ∈ S → agree y k d p)) hl H
  exact ⟨y,hy,collect hM (fun p hp => (hv p (mem_union_right _ hp)).1),
    fun p hp => (hv p (mem_union_left _ hp)).2 hp⟩

theorem universal (hk : 0 < k) (hM : 0 < M) (hS : ∀ p ∈ S, Nat.Prime p)
    (hs : folded k d s) (H : ℕ) : possible n k d M S H ↔
      ∀ p ∈ S, criterion n k d s p (M.factorization p) := by
  rw [joint hk hM hS]
  exact forall_congr' fun p => forall_congr' fun h => local_iff (hS p h) hk hs

theorem big (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (ht : k < p) :
    reachable n k d p (p ^ e) ↔ clipped n k d p e := by
  by_cases he : e = 0
  · rw [he,pow_zero]
    obtain ⟨m,_,hm⟩ := (ShiftRatio.compatible (d := d) (z := 0) hp ho hk).mpr (by simp)
    exact iff_of_true ⟨m,by simp [Nat.ModEq,Nat.mod_one],hm⟩ (by simp [clipped])
  exact odd_high hp ho hk
    (ht.trans_le (Nat.le_self_pow (by omega : e ≠ 0) _))

def first (n k d p : ℕ) :=
  p ^ (min ((lcmInterval n k).factorization p) ((lcmInterval (n + d) k).factorization p) + 1)

theorem detects (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (ht : k < p) (hM : 0 < M) :
    ¬reachable n k d p (p ^ M.factorization p) ↔
    ¬agree n k d p ∧ first n k d p ∣ M := by
  rw [big hp ho hk ht,first,hp.pow_dvd_iff_le_factorization hM.ne']
  unfold agree clipped
  omega

theorem separate (hk : 0 < k) (hM : 0 < M)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ k < p) (T : Set ℕ) (H : ℕ) :
    (¬∃ n ∈ T, possible n k d M S H) ↔
      ∀ n ∈ T, ∃ p ∈ S, ¬agree n k d p ∧ first n k d p ∣ M := by
  simp only [joint hk hM (fun p hp => (hS p hp).1)]
  push Not
  exact forall_congr' fun n => forall_congr' fun _ => exists_congr fun p =>
    and_congr_right fun hp => detects (hS p hp).1 (hS p hp).2.1 hk (hS p hp).2.2 hM

end Erdos677.RelayMod
