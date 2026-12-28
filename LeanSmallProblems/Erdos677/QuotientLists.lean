module

public import LeanSmallProblems.Erdos677.QuotientTaylor
public import LeanSmallProblems.Erdos677.Row

/-!
# 固定间距时只取右段的有限除数表

每行由 k、d、周期类 a 和行号 i 生成。验算全表不需要给定高度上限。
-/

@[expose] public section
namespace Erdos677.QuotientLists
open Finset QuotientTaylor Period

variable {n k d i a b : ℕ}

theorem flip {u v x : ℕ} (hx : x = u + v + k + 1) (hd : x ∣ lcmInterval u k) :
    x ∣ lcmInterval v k := by
  apply (Cross.recover hd).symm.dvd.trans
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hy
  exact (Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)).trans
    (dvd_lcmInterval (by omega) (by omega))

def window (k d i : ℕ) := lcmInterval (d+i-k-1) k

theorem reflect (hd : k ≤ d) (hi : 0 < i) (n : ℕ) :
    n + d + i ∣ lcmInterval n k ↔ n + d + i ∣ window k d i := by
  unfold window
  exact ⟨flip (by omega),flip (by omega)⟩

def table (k d a i : ℕ) : Finset ℕ :=
  (window k d i).divisors.filter fun x =>
    d + i ≤ x ∧ x ≡ a + d + i [MOD Nat.lcmUpto (k-1)] ∧
    (k.factorial : ℤ) * (x : ℤ) ^ 3 ∣ QuotientBudget.scale k 3 * value k d a i 3 x

theorem at_site (k d a i x : ℕ) :
    x ∈ table k d a i ↔ x ∣ window k d i ∧ d + i ≤ x ∧
      x ≡ a + d + i [MOD Nat.lcmUpto (k-1)] ∧ valid k d a i 3 x := by
  have h : window k d i ≠ 0 := (lcmInterval_pos _ _).ne'
  rw [table,mem_filter,Nat.mem_divisors,and_iff_left h,valid]

theorem joint (hk : 0 < k) (hd : k ≤ d) :
    (∀ i ∈ Ioc 0 k, n + d + i ∈ table k d a i) ↔
    n ≡ a [MOD Nat.lcmUpto (k-1)] ∧ lcmInterval (n + d) k = lcmInterval n k := by
  constructor
  · intro h
    have hm := ((at_site _ _ _ _ _).mp (h k (mem_Ioc.mpr ⟨hk,le_rfl⟩))).2.2.1
    have ha : n ≡ a [MOD Nat.lcmUpto (k-1)] :=
      Nat.ModEq.add_right_cancel' d (Nat.ModEq.add_right_cancel' k hm)
    refine ⟨ha,(QuotientDecision.three hk (by omega)).mpr ?_⟩
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    obtain ⟨i,hi,rfl⟩ : ∃ i ∈ Ioc 0 k, x = n + d + i :=
      ⟨x - (n+d),mem_Ioc.mpr (by omega),by omega⟩
    exact (row_iff ha i 3).mpr ((at_site _ _ _ _ _).mp (h i hi)).2.2.2
  rintro ⟨ha,hc⟩ i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  apply (at_site _ _ _ _ _).mpr
  refine ⟨(reflect hd hl n).mp ?_,by omega,(ha.add_right d).add_right i,
    (row_iff ha i 3).mp (QuotientRead.necessary hc _)⟩
  rw [← hc]
  exact dvd_lcmInterval (by omega) (by omega)

def starts (k d a : ℕ) : Finset ℕ :=
  ((table k d a 1).image fun x => x - (d + 1)).filter fun n =>
    ∀ i ∈ Ioc 0 k, n + d + i ∈ table k d a i

theorem exact (hk : 0 < k) (hd : k ≤ d) :
    n ∈ starts k d a ↔
      n ≡ a [MOD Nat.lcmUpto (k-1)] ∧ lcmInterval (n + d) k = lcmInterval n k := by
  rw [← joint hk hd,starts,mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  exact mem_image.mpr ⟨_,h 1 (mem_Ioc.mpr ⟨one_pos,hk⟩),by omega⟩

theorem size (hk : 0 < k) (hd : k ≤ d) (a : ℕ) : (starts k d a).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨ha,he⟩ := (exact hk hd).mp hx
  obtain ⟨hb,hf⟩ := (exact hk hd).mp hy
  exact residue_unique (hk.trans_le hd) hk (ha.trans hb.symm) he hf

theorem empty_iff (hk : 0 < k) (hd : k ≤ d) :
    (∀ a < Nat.lcmUpto (k-1), starts k d a = ∅) ↔
      ∀ n, lcmInterval (n + d) k ≠ lcmInterval n k := by
  constructor
  · intro h n hc
    have ht := (exact hk hd).mpr ⟨(Nat.mod_modEq n _).symm,hc⟩
    rw [h _ (Nat.mod_lt _ (Nat.lcmUpto_pos _))] at ht
    exact notMem_empty _ ht
  intro h a _
  exact eq_empty_iff_forall_notMem.mpr fun n hn => h n ((exact hk hd).mp hn).2

end Erdos677.QuotientLists
