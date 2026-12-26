module

public import LeanSmallProblems.Erdos677.RootWindows
public import LeanSmallProblems.Erdos677.AdjustedGap
public import LeanSmallProblems.Erdos677.PrecisionSaving

/-!
# 一个根上两个相邻反向窗口与全族的等价性

对修正后的根，按长度一次选定阶数。若根失败，存在同一个素数，
使所有避开相应剩余类的非空保留集在这一阶同时失败。
-/

@[expose] public section
namespace Erdos677.RatioGap.Observation
open Finset

variable {k m n i : ℕ} {p p' : Observation k} {z : ℤ}

def order (k : ℕ) := if 10 ≤ k then k - 5 else k - 1

theorem final_size (hk : 2 ≤ k) (hm : n + k ≤ m) (h : envelope m n k) :
    Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) <
      (m+n+k+1)^(order k + 1) := by
  unfold order
  split
  · rename_i hk'
    rw [show k-5+1 = k-4 by omega]
    exact PrecisionSaving.saving hk' hm h (envelope_gap_plus (by omega) hm h)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact WindowCover.dist_bound (by omega)

/-- 保留集族可以任意指定，只要每个素因子都被某一个保留集完全避开。 -/
theorem decisive {ι : Type*} {S : ι → Finset ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (h : envelope m n k)
    (hs : ∀ i, S i ⊆ Ioc 0 k) (hc : DeletionCover.covers m n k S) :
    (∀ i, DeletionCover.probe m n k (S i) (order k)) ↔ lcmInterval m k = lcmInterval n k := by
  constructor
  · intro ht
    rw [← HeightProbe.dist_zero_iff]
    by_contra hn
    exact (final_size hk hm h).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (DeletionCover.normalized_dvd hs hc ht))
  · exact fun he i ↦ DeletionCover.of_eq (hs i) he _

/-- 一处不相等给出一个同时阻断一整族保留集的素数。 -/
theorem common_failure (hk : 2 ≤ k) (hm : n + k ≤ m) (h : envelope m n k)
    (hne : lcmInterval m k ≠ lcmInterval n k) :
    ∃ l : ℕ, l.Prime ∧ l ∣ m+n+k+1 ∧
      ∀ T ⊆ Ioc 0 k, T.Nonempty → (∀ t ∈ T, ¬ l ∣ n+t) →
        ¬ DeletionCover.probe m n k T (order k) := by
  let J := {T : Finset ℕ // T ⊆ Ioc 0 k ∧ T.Nonempty ∧ DeletionCover.probe m n k T (order k)}
  let S : J → Finset ℕ := fun t ↦ t.val
  by_contra! hb
  have hc : DeletionCover.covers m n k S := by
    intro l hl hd
    obtain ⟨T,hs,ht,hf,ha⟩ := hb l hl hd
    exact ⟨⟨T,hs,ht,ha⟩,hf⟩
  exact hne ((decisive hk hm h (fun i ↦ i.property.1) hc).mp (fun i ↦ i.property.2.2))

def pairPass (p : Observation k) (z : ℤ) (i : ℕ) :=
  p.minusTest z {i} (order k) ∧ p.minusTest z {i+1} (order k)

theorem pair_iff (hk : 2 ≤ k) (h : p.admissible z) (hi : 0 < i) (hi' : i + 1 ≤ k) :
    p.pairPass z i ↔ lcmInterval (p.leftStart z) k = lcmInterval (p.rightStart z) k := by
  rw [pairPass,p.reverse_iff h,p.reverse_iff h]
  have hs : ∀ t ∈ Icc i (i+1), t ∈ Ioc 0 k := by
    intro t ht
    rw [mem_Icc] at ht
    rw [mem_Ioc]
    omega
  have ha := hs i (mem_Icc.mpr (by omega))
  have hb := hs (i+1) (mem_Icc.mpr (by omega))
  constructor
  · intro ht
    by_contra he
    obtain ⟨l,hl,_,hf⟩ := common_failure hk h.1.1.1.1 (((p.accepts_iff hk).mp h.1).2) he
    have aux (j : ℕ) (hj : j ∈ Ioc 0 k)
        (hp : DeletionCover.probe (p.leftStart z) (p.rightStart z) k {j} (order k)) :
        l ∣ p.rightStart z + j := by
      by_contra hn
      exact hf {j} (singleton_subset_iff.mpr hj) (singleton_nonempty _) (by simpa using hn) hp
    have h₁ := aux i ha ht.1
    have h₂ := aux (i+1) hb ht.2
    rw [← add_assoc] at h₂
    exact hl.not_dvd_one ((Nat.dvd_add_right h₁).mp h₂)
  · intro he
    exact ⟨DeletionCover.of_eq (singleton_subset_iff.mpr ha) he _,
      DeletionCover.of_eq (singleton_subset_iff.mpr hb) he _⟩

theorem pair_joint (hk : 2 ≤ k) (h : p.admissible z) (hi : 0 < i) (hi' : i + 1 ≤ k) :
    p.pairPass z i ↔ p.joint z :=
  (pair_iff hk h hi hi').trans (p.joint_windows_iff hk h).symm

theorem pair_matrix (hk : 2 ≤ k) (h : p.admissible z) (hi : 0 < i) (hi' : i + 1 ≤ k) :
    p.pairPass z i ↔ p.matrix z :=
  (pair_iff hk h hi hi').trans (p.matrix_iff h)

theorem pair_reject (hk : 2 ≤ k) (h : p.admissible z) (hi : 0 < i) (hi' : i + 1 ≤ k)
    (hl : p.link p') (hf : p'.covers m n) (hbad : ¬ p.pairPass z i) :
    0 < Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff]
  intro he
  exact hbad ((pair_iff hk h hi hi').mpr
    ((overlap_collision hk hl h.1).mp ⟨m,n,hf,he⟩).2)

/-- 同一个素数在所有覆盖同一点的观测中有效。 -/
theorem common_prime (hk : 2 ≤ k) (h : p.admissible z) (hn : ¬ p.joint z) :
    ∃ l : ℕ, l.Prime ∧ l ∣ p.sumCtr z ∧
      ∀ p' : Observation k, p'.covers (p.leftStart z) (p.rightStart z) →
        ∀ T ⊆ Ioc 0 k, T.Nonempty → (∀ t ∈ T, ¬ l ∣ p.col z t) →
          ¬ p'.minusTest (p.transfer p' z) T (order k) := by
  have he := ((p.accepts_iff hk).mp h.1).2
  obtain ⟨l,hl,hd,hf⟩ := common_failure hk h.1.1.1.1 he (mt (p.joint_windows_iff hk h).mpr hn)
  refine ⟨l,hl,by rwa [(p.terms h).2.2.2],?_⟩
  intro p' hc T ht hT hv ha
  have hh := (p'.accepts_iff hk).mpr ⟨hc,he⟩
  have hp := (p'.reverse_iff (p'.encode hh) T (order k)).mp ha
  rw [(p'.starts hh).1,(p'.starts hh).2] at hp
  rw [(p.terms h).2.1] at hv
  exact hf T ht hT hv hp

end Erdos677.RatioGap.Observation
