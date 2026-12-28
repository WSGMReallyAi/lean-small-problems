module

public import LeanSmallProblems.Erdos677.FoldQuotient

/-!
# 任意指定低位的最高幂相容性

允许每个素数选自己的起点低位和保留精度。二进制用折叠间距后的两个
端点商判定，奇素数把所有未读位合成一次提升。
-/

@[expose] public section
namespace Erdos677.FoldClass
open Finset ShiftPulse ShiftBinary ShiftPeak ShiftEven FoldQuotient
variable {n m k d s q p j : ℕ}

def reachable (n k d p q : ℕ) := ∃ a, a ≡ n [MOD q] ∧ agree a k d p

def folded (k d s : ℕ) := s ≤ top k ∧
  (d ≡ s [MOD 2 * top k] ∨ d + s ≡ 0 [MOD 2 * top k])

theorem select (hk : 0 < k) (d : ℕ) : ∃ s, folded k d s := by
  have := (span hk).1
  have hv := Nat.mod_lt d (by omega : 0 < 2 * top k)
  by_cases h : d % (2 * top k) ≤ top k
  · exact ⟨_,h,Or.inl (Nat.mod_mod _ _).symm⟩
  refine ⟨2 * top k - d % (2 * top k),by omega,Or.inr ?_⟩
  unfold Nat.ModEq
  rw [Nat.add_mod,Nat.mod_eq_of_lt (show 2 * top k - d % (2 * top k) < 2 * top k by omega),
    Nat.add_sub_of_le hv.le,Nat.mod_self,Nat.zero_mod]

lemma passing (hk : 0 < k) (he : agree n k d 2) : pass n k d := by
  have ht := (span hk).1
  refine ⟨balance Nat.prime_two hk ht he,?_⟩
  rw [top,mul_comm,← pow_succ]
  exact balance Nat.prime_two hk (by rw [pow_succ,← top]; omega) he

lemma lift (hk : 0 < k) (hq : q ∣ 2 ^ Nat.log 2 k)
    (hm : m ≡ n [MOD q]) (he : pass m k d) : reachable n k d 2 q := by
  obtain ⟨a,ha,hh⟩ := ShiftEven.extend hk he
  exact ⟨a,(ha.of_dvd (hq.trans (pow_dvd_pow 2 (Nat.le_succ _)))).trans hm,hh⟩

lemma straight (hk : 0 < k) (hq : q ∣ 2 ^ Nat.log 2 k) (hd : d ≡ s [MOD 2 * top k])
    (he : reachable n k d 2 q) : reachable n k s 2 q := by
  obtain ⟨a,ha,h⟩ := he
  obtain ⟨h₁,h₂⟩ := passing hk h
  have := (span hk).1
  exact lift hk hq ha ⟨h₁.trans (ShiftPeak.congr ((hd.add_left a).of_dvd (dvd_mul_left _ _))
    (by omega) _),h₂.trans (ShiftPeak.congr (hd.add_left _) (by omega) _)⟩

lemma turn (hk : 0 < k) (hq : q ∣ 2 ^ Nat.log 2 k) (hd : d + s ≡ 0 [MOD 2 * top k])
    (he : reachable n k d 2 q) : reachable (n + d) k s 2 q := by
  obtain ⟨a,ha,h⟩ := he
  obtain ⟨h₁,h₂⟩ := passing hk h
  have := (span hk).1
  have hv : a + d + s ≡ a [MOD 2 * top k] := by simpa [add_assoc] using hd.add_left a
  exact lift hk hq (ha.add_right d) ⟨h₁.symm.trans (ShiftPeak.congr
    (hv.symm.of_dvd (dvd_mul_left _ _)) (by omega) _),
    h₂.symm.trans (ShiftPeak.congr hv.symm (by omega) _)⟩

theorem reverse (hk : 0 < k) (hq : q ∣ 2 ^ Nat.log 2 k) (hd : d + s ≡ 0 [MOD 2 * top k]) :
    reachable n k d 2 q ↔ reachable (n + d) k s 2 q := by
  refine ⟨turn hk hq hd,fun h => ?_⟩
  obtain ⟨a,ha,he⟩ := turn hk hq (show s + d ≡ 0 [MOD 2 * top k] by rwa [add_comm]) h
  have hm : n + d + s ≡ n [MOD 2 * top k] := by simpa [add_assoc] using hd.add_left n
  exact ⟨a,ha.trans (hm.of_dvd ((hq.trans (pow_dvd_pow 2 (Nat.le_succ _))).trans
    (dvd_mul_left (top k) 2))),he⟩

def gate (n k d s q : ℕ) :=
  let a := if d ≡ s [MOD 2 * top k] then n else n + d
  (a + k) / q ≠ (a + s) / q

theorem binary (hk : 0 < k) (hq : q ∣ 2 ^ Nat.log 2 k) (hs : folded k d s) :
    reachable n k d 2 q ↔ gate n k d s q := by
  unfold gate
  split
  · rename_i h
    exact (Iff.intro (straight hk hq h) (straight hk hq h.symm)).trans
      (projection hk hs.1 hq)
  · rename_i h
    exact (reverse hk hq (hs.2.resolve_left h)).trans (projection hk hs.1 hq)

def oddGate (n k d p j : ℕ) :=
  ¬ShiftLift.full k d (p ^ j) (p ^ (Nat.log p k + 1 - j)) ∨ balanced n k d (p ^ j)

theorem odd (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (hj : j ≤ Nat.log p k) :
    reachable n k d p (p ^ j) ↔ oddGate n k d p j := by
  have hq := pow_pos hp.pos j
  have he : p ^ j * p ^ (Nat.log p k + 1 - j) = p ^ (Nat.log p k + 1) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have ht := Nat.lt_pow_succ_log_self hp.one_lt k
  rw [oddGate,silent,← ShiftLift.criterion (ho.pow) hq]
  constructor
  · rintro ⟨a,ha,hh⟩
    have hz : diff a k d (p ^ (Nat.log p k + 1)) = 0 := by
      rw [diff,balance hp hk ht hh,sub_self]
    by_cases h : diff a k d (p ^ j) = 0
    · exact ShiftLift.quiet ho.pow hq ((ShiftPulse.congr ha.symm k d hq).trans h)
    have hv : ShiftLift.can a k d (p ^ j) (p ^ (Nat.log p k + 1 - j)) 0 :=
      ⟨0,mem_range.mpr (pow_pos hp.pos _),by simpa only [zero_mul,add_zero,he] using hz⟩
    exact (ShiftLift.criterion ho.pow hq).mpr (Or.inl
      (((ShiftLift.criterion ho.pow hq).mp hv).resolve_right h))
  rintro ⟨t,_,hh⟩
  rw [he] at hh
  obtain ⟨a,i,ha,hm⟩ := ShiftBack.extend hp ho (Nat.pow_le_of_le_log hk.ne' le_rfl) ht hh
  have hv : n + t * p ^ j ≡ n [MOD p ^ j] := by simp [Nat.ModEq]
  exact ⟨a,(hm.of_dvd (pow_dvd_pow p (by omega : j ≤ Nat.log p k + 1))).trans hv,
    (witness hp hk).mpr ⟨i,ha⟩⟩

def ready (n k d s p j : ℕ) := if p = 2 then gate n k d s (2 ^ j) else oddGate n k d p j

theorem joint {S : Finset ℕ} (hk : 0 < k) (hs : folded k d s)
    (hS : ∀ p ∈ S, Nat.Prime p) (b e : ℕ → ℕ) (he : ∀ p ∈ S, e p ≤ Nat.log p k) (H : ℕ) :
    (∃ a, H ≤ a ∧ ∀ p ∈ S, a ≡ b p [MOD p ^ e p] ∧ agree a k d p) ↔
    ∀ p ∈ S, ready (b p) k d s p (e p) := by
  have iff₁ (p) (h : p ∈ S) : reachable (b p) k d p (p ^ e p) ↔ ready (b p) k d s p (e p) := by
    rw [ready]
    split
    · subst p
      exact binary hk (pow_dvd_pow 2 (he 2 h)) hs
    · rename_i h₂
      exact odd (hS p h) (Nat.odd_iff.mpr ((hS p h).eq_two_or_odd.resolve_left h₂)) hk (he p h)
  refine ⟨fun ⟨a,_,ha⟩ p h => (iff₁ p h).mp ⟨a,ha p h⟩,fun hv => ?_⟩
  apply ShiftGlue.lift hS
  intro p h
  obtain ⟨a,ha,hu⟩ := (iff₁ p h).mpr (hv p h)
  obtain ⟨i,hi⟩ := ShiftGlue.box (hS p h) hk a hu
  exact ⟨a,i + e p,fun m hm => ⟨(hm.of_dvd (pow_dvd_pow p (Nat.le_add_left _ _))).trans ha,
    (hi m (hm.of_dvd (pow_dvd_pow p (Nat.le_add_right _ _)))).1⟩⟩

end Erdos677.FoldClass
