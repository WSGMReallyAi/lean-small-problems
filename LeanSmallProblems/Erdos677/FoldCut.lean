module

public import LeanSmallProblems.Erdos677.FoldClass

/-!
# 从指定低位的可行性直接读出所有素数的最优损耗界

用同一个规则处理偶素数和奇素数。对最高仍有自由的活跃层，
任一非零起点类都能原封不动提升。因而两端都能实现。
-/

@[expose] public section
namespace Erdos677.FoldCut
open Finset ShiftPulse ShiftTree ShiftRatio ShiftPeak ShiftBinary FoldClass FoldQuotient
variable {n k d s q p j : ℕ}

def free (k d s p j : ℕ) := if p = 2 then k / (2 ^ j) ≠ s / (2 ^ j)
  else ¬ShiftLift.full k d (p ^ j) (p ^ (Nat.log p k + 1 - j))

def live (k d s p j : ℕ) := active k d (p ^ j) ∧ free k d s p j

lemma binary_gate (hs : folded k d s) (hq : q ∣ 2 ^ Nat.log 2 k)
    (hn : diff n k d q ≠ 0) : gate n k d s q ↔ k / q ≠ s / q := by
  have hp := Nat.pos_of_dvd_of_pos hq (by positivity)
  have hv : q ∣ 2 * top k := (hq.trans (pow_dvd_pow 2 (Nat.le_succ _))).trans
    (dvd_mul_left (top k) 2)
  have h := fun he => hn (silent.mp he)
  rw [FoldQuotient.zero] at h
  unfold gate
  split
  · rename_i hd
    rw [ShiftPeak.congr ((hd.add_left _).of_dvd hv) hp] at h
    exact not_congr (tie hp (mt FoldQuotient.zero.mp h))
  · rename_i hd
    have ht : n + d + s ≡ n [MOD 2 * top k] := by
      simpa [add_assoc] using (hs.2.resolve_left hd).add_left n
    rw [← ShiftPeak.congr (ht.of_dvd hv) hp] at h
    exact not_congr (tie hp (mt FoldQuotient.zero.mp (Ne.symm h)))

theorem open_iff (hk : 0 < k) (hs : folded k d s) (hp : p.Prime) (hj : j ≤ Nat.log p k)
    (hn : diff n k d (p ^ j) ≠ 0) :
    reachable n k d p (p ^ j) ↔ free k d s p j := by
  rw [free]
  split
  · subst p
    rw [binary hk (pow_dvd_pow _ hj) hs,binary_gate hs (pow_dvd_pow _ hj) hn]
  · rename_i h
    rw [odd hp (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h)) hk hj,oddGate,silent,
      or_iff_left hn]

theorem forced (hk : 0 < k) (hs : folded k d s) (hp : p.Prime) (hj : j ≤ Nat.log p k)
    (he : agree n k d p) (hl : ¬live k d s p j) : diff n k d (p ^ j) = 0 := by
  by_contra hn
  exact hl ⟨of_not_not fun h => hn (fixed _ (pow_pos hp.pos _) h),
    (open_iff hk hs hp hj hn).mp ⟨n,Nat.ModEq.refl _,he⟩⟩

instance (k d s p j : ℕ) : Decidable (live k d s p j) := by
  unfold live free active ShiftLift.full
  split <;> infer_instance

def levels (k d s p : ℕ) := insert 0 ((Ioc 0 (Nat.log p k)).filter (live k d s p))

def last (k d s p : ℕ) := (levels k d s p).max' ⟨0,mem_insert_self ..⟩

def budget (k d s p : ℕ) := cap k d p (last k d s p)

theorem end_spec (k d s p : ℕ) : last k d s p ≤ Nat.log p k ∧
    (last k d s p = 0 ∨ live k d s p (last k d s p)) := by
  have h : last k d s p ∈ levels k d s p := max'_mem ..
  rw [levels,mem_insert,mem_filter,mem_Ioc] at h
  rcases h with h|h
  · exact ⟨by omega,Or.inl h⟩
  exact ⟨h.1.2,Or.inr h.2⟩

theorem before (hj : j ≤ Nat.log p k) (h : live k d s p j) : j ≤ last k d s p := by
  apply le_max'
  by_cases h₀ : j = 0
  · rw [h₀]; exact mem_insert_self ..
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hj⟩,h⟩)

theorem truncate (hk : 0 < k) (hs : folded k d s) (hp : p.Prime) (he : agree n k d p) :
    amount n k d p = score n k d p (last k d s p) := by
  rw [ShiftRatio.read _ _ _ hp]
  symm
  apply sum_subset (Ioc_subset_Ioc_right (end_spec k d s p).1)
  intro j hj h
  apply forced hk hs hp (mem_Ioc.mp hj).2 he
  exact fun hl => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,before (mem_Ioc.mp hj).2 hl⟩)

theorem upper (hk : 0 < k) (hs : folded k d s) (hp : p.Prime) (he : agree n k d p) :
    |amount n k d p| ≤ budget k d s p := by
  rw [truncate hk hs hp he]
  exact bound _ _ _ _ hp.pos

lemma some_class (hk : 0 < k) (hs : folded k d s) (hne : k ≠ s) (hp : p.Prime) :
    ∃ n, agree n k d p := by
  suffices reachable 0 k d p (p ^ 0) by
    obtain ⟨n,_,h⟩ := this
    exact ⟨n,h⟩
  rcases hp.eq_two_or_odd with rfl|ho
  · rw [binary hk (pow_dvd_pow _ (Nat.zero_le _)) hs,gate,pow_zero]
    simp only [Nat.div_one,ne_eq,add_right_inj,hne,not_false_eq_true]
  rw [odd hp (Nat.odd_iff.mpr ho) hk (Nat.zero_le _),oddGate]
  exact Or.inr (silent.mpr (ShiftPulse.zero _ (by simp) (by simp)))

theorem attain (hk : 0 < k) (hs : folded k d s) (hne : k ≠ s) (hp : p.Prime)
    {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ n, agree n k d p ∧ amount n k d p = z * budget k d s p := by
  let N := last k d s p
  obtain ⟨hl,hh⟩ := end_spec k d s p
  rcases hh with h|h
  · obtain ⟨n,he⟩ := some_class hk hs hne hp
    exact ⟨n,he,by rw [truncate hk hs hp he]; simp [budget,h,score,cap]⟩
  obtain ⟨a,ha⟩ := extreme k d N hp.pos hz
  have hv := ha N le_rfl h.1
  obtain ⟨n,hn,he⟩ := (open_iff hk hs hp hl (show diff a k d (p ^ N) ≠ 0 by omega)).mpr h.2
  refine ⟨n,he,?_⟩
  rw [truncate hk hs hp he,transfer hp.pos hn,score,budget,cap,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro e hmem
  split
  · simpa using ha e (mem_Ioc.mp hmem).2 ‹_›
  · simpa using fixed a (pow_pos hp.pos _) ‹_›

end Erdos677.FoldCut
