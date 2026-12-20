module

public import LeanSmallProblems.Erdos677.Threshold

/-!
# Erdős 677 通过全局大小条件后任意单行的检验

把一行缺失的因子与全局缺失的因子比较，消去高度条件里的阶乘。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period
open scoped Nat

private lemma loss_dvd (a : ℕ) {k : ℕ} (hk : 0 < k) :
    (k - 1)! ∣ Nat.lcmUpto k * loss a k := by
  obtain ⟨w,hw⟩ := base_dvd a k
  have hw' : 0 < w := Nat.pos_of_dvd_of_pos
    (show w ∣ lcmInterval a k by rw [hw]; exact dvd_mul_left _ _) (lcmInterval_pos a k)
  have hh := scale_dvd hk (dvd_of_eq hw.symm)
  rw [← recover,hw,← mul_assoc,mul_comm (loss a k),mul_comm _ w,mul_comm _ w] at hh
  exact Nat.dvd_of_mul_dvd_mul_left hw' hh

theorem deficit {m n k : ℕ} (hk : 0 < k) (hl : large m n k) :
    coef m n k * lcmInterval m k ≤ Nat.lcmUpto k * (lcmInterval m k).gcd (lcmInterval n k) := by
  let g := (loss m k).gcd (loss n k)
  let H := (lcmInterval m k).gcd (lcmInterval n k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (loss_pos _ _)
  have hf := Nat.dvd_gcd (loss_dvd m hk) (loss_dvd n hk)
  rw [Nat.gcd_mul_left] at hf
  have hh : (k - 1)! ≤ Nat.lcmUpto k * g :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hg) hf
  have ha : g * coef m n k = loss m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  apply Nat.le_of_mul_le_mul_left _ hg
  rw [← mul_assoc,ha,recover]
  apply le_trans hl
  change (k - 1)! * total m n k * Nat.lcmUpto k ≤ g * (Nat.lcmUpto k * H)
  rw [mul_assoc,mul_comm (total _ _ _),show Nat.lcmUpto k * total m n k = H from full_mass _ _ _,
    ← mul_assoc g,mul_comm g]
  exact Nat.mul_le_mul_right _ hh

private lemma row_cover {m n k i : ℕ} (hi : i ∈ Ioc 0 k) :
    (m + i).gcd (lcmInterval n k) ∣
      Nat.lcmUpto k * Overlap.mass m n k (row k i) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp h
  by_cases he : e = 0
  · simp [he]
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp h
  obtain ⟨y,hy,ht⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  have hz : (i,y - n) ∈ row k i :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_Ioc.mpr (by omega)⟩,rfl⟩
  have hh : p ^ e ∣ cell m n (i,y - n) := by
    simpa only [cell,Nat.add_sub_of_le h₁.le] using Nat.dvd_gcd hx ht
  exact (hh.trans (cell_dvd m n k (i,y - n))).trans
    (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hz))

theorem row_lower {m n k i : ℕ} (hk : 0 < k) (hi : i ∈ Ioc 0 k) (hl : large m n k) :
    coef m n k * (m + i) ≤ (Nat.lcmUpto k) ^ 2 * Overlap.mass m n k (row k i) := by
  let H := (lcmInterval m k).gcd (lcmInterval n k)
  let u := lcmInterval m k / H
  let L := Nat.lcmUpto k
  let W := Overlap.mass m n k (row k i)
  have hH : 0 < H := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hu : H * u = lcmInterval m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hu' : 0 < u := Nat.pos_of_dvd_of_pos
    (show u ∣ lcmInterval m k by rw [← hu]; exact dvd_mul_left _ _) (lcmInterval_pos _ _)
  have hb : coef m n k * u ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [mul_left_comm,hu,mul_comm H]
    exact deficit hk hl
  have hx : m + i ∣ u * lcmInterval n k := by
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    apply (show m + i ∣ lcmInterval m k from dvd_lcmInterval (by omega) (by omega)).trans
    rw [← hu,mul_comm H]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have h : m + i ∣ u * (L * W) := by
    apply dvd_trans _ (Nat.mul_dvd_mul_left u (row_cover (m := m) (n := n) hi))
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hx
  have hw : 0 < W := prod_pos fun _ hz ↦ packet_pos _ _ _ (mem_filter.mp hz).1
  have hle := Nat.le_of_dvd (Nat.mul_pos hu' (Nat.mul_pos (Nat.lcmUpto_pos _) hw)) h
  apply (Nat.mul_le_mul_left _ hle).trans
  rw [← mul_assoc,sq,mul_assoc L]
  exact Nat.mul_le_mul_right _ hb

theorem single {m n k i : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (hi : i ∈ Ioc 0 k) (hu : (Nat.lcmUpto k) ^ 3 ≤ m + i) :
    lcmInterval m k = lcmInterval n k ↔
      large m n k ∧ coef n m k < coef m n k ∧ fits m n k (row k i) (coef n m k) (coef m n k) := by
  have hs : row k i ⊆ grid k := filter_subset _ _
  refine ⟨fun h ↦ ⟨large_of_eq hk h,strict hk hm h,whole hs ((exact_ratio m n k).mp h)⟩,?_⟩
  rintro ⟨hl,hab,hf⟩
  refine (test hs hk hm ?_).mpr ⟨hl,hab,hf⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.lcmUpto_pos k) 2)
  rw [← mul_assoc,← pow_succ,mul_comm _ (coef m n k)]
  exact (Nat.mul_le_mul_left _ hu).trans (row_lower hk hi hl)

end Erdos677.Signal
