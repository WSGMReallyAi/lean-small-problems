module

public import LeanSmallProblems.Erdos677.Readout

/-!
# Erdős 677 的单行唯一性与起点唯一性
-/

@[expose] public section
namespace Erdos677.Readout
open Finset Packets

def row (k i : ℕ) := (grid k).filter fun z ↦ z.1 = i

def outside (x k : ℕ) := x / x.gcd (Nat.lcmUpto k)

theorem row_mass {m n k i : ℕ} (hi : i ∈ Ioc 0 k)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    Overlap.mass m n k (row k i) = outside (m + i) k := by
  have hs : row k i ⊆ grid k := filter_subset _ _
  apply exact_product (m := m) (n := n) (H := k) (A := m + i) le_rfl hs
  · intro z hz
    have h := (mem_filter.mp hz).2
    unfold cell
    rw [h]
    exact Nat.gcd_dvd_left _ _
  · intro b hb
    have hx : m + i ∣ lcmInterval n k :=
      (dvd_lcmInterval (by have := mem_Ioc.mp hi; omega)
        (by have := mem_Ioc.mp hi; omega)).trans hd
    apply (Cross.recover hx).symm.dvd.trans
    apply Finset.lcm_dvd
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
    have hz : (i,y - n) ∈ row k i := mem_filter.mpr
      ⟨mem_product.mpr ⟨hi,mem_Ioc.mpr (by omega)⟩,rfl⟩
    simpa only [cell,Nat.add_sub_of_le h₁.le] using hb _ hz

/-- 有碰撞且这一行的去公因子部分足够大时，单行条件精确识别系数对。 -/
theorem row_iff {m n k i d X A B : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hk : 0 < k) (hd : k ≤ d) (hi : i ∈ Ioc 0 k)
    (hw : Period.budget k d X ^ 3 ≤ outside (m + i) k ^ 2)
    (he : lcmInterval m k = lcmInterval n k) :
    allowed (Period.budget k d X) A B ∧ fits m n k (row k i) A B ↔
      A = Period.coef n m k ∧ B = Period.coef m n k := by
  constructor
  · rintro ⟨ha,hf⟩
    rw [← row_mass hi he.dvd] at hw
    exact identify hm hx hk hd (filter_subset _ _) hw ha hf he
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨Period.coef_pos _ _ _,Period.strict hk (by omega) he,Period.coprime _ _ _,
      Nat.le_of_dvd (Period.budget_pos _ _ _) (Period.squeeze hm hx (by omega) hk)⟩,
      fun _ hz ↦ sample (mem_filter.mp hz).1 ((Period.exact_ratio m n k).mp he)⟩

/-- 一个不含格子数据的高度条件，足以同时使用所有行。 -/
theorem all_rows {m k T : ℕ} (h : (Nat.lcmUpto k) ^ 2 * T ^ 3 ≤ (m + 1) ^ 2)
    {i : ℕ} (hi : 0 < i) : T ^ 3 ≤ outside (m + i) k ^ 2 := by
  let L := Nat.lcmUpto k
  have hl : 0 < L := Nat.lcmUpto_pos k
  have hu : m + i ≤ L * outside (m + i) k := by
    have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left (m + i) L)
    calc
      _ = (m + i).gcd L * outside (m + i) k := he.symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_of_dvd hl (Nat.gcd_dvd_right _ _))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hl 2)
  rw [← mul_pow]
  exact h.trans (Nat.pow_le_pow_left ((show m + 1 ≤ m + i by omega).trans hu) _)

end Erdos677.Readout

namespace Erdos677.Period

private lemma ordered {a b d k : ℕ} (hab : a < b) (hd : 0 < d) (hk : 0 < k) :
    prodI (b + d) k * prodI a k < prodI (a + d) k * prodI b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hp (n t : ℕ) : 0 < prodI n t := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
    have ht : (b + d + k + 1) * (a + k + 1) < (a + d + k + 1) * (b + k + 1) := by
      nlinarith [Nat.mul_lt_mul_of_pos_right hab hd]
    have hs : prodI (b + d) k * prodI a k ≤ prodI (a + d) k * prodI b k := by
      by_cases h : k = 0
      · simp [h,prodI]
      exact (ih (by omega)).le
    simp only [prodI]
    rw [mul_mul_mul_comm (b + d + k + 1),mul_mul_mul_comm (a + d + k + 1)]
    exact Nat.mul_lt_mul_of_lt_of_le ht hs (Nat.mul_pos (hp _ _) (hp _ _))

/-- 固定 k,d 和乘积比，起点至多一个。 -/
theorem start_unique {a b d k A B : ℕ} (hd : 0 < d) (hk : 0 < k) (hA : 0 < A)
    (ha : prodI (a + d) k * A = prodI a k * B)
    (hb : prodI (b + d) k * A = prodI b k * B) : a = b := by
  have h : prodI (b + d) k * prodI a k = prodI (a + d) k * prodI b k := by
    apply Nat.eq_of_mul_eq_mul_right hA
    rw [mul_right_comm,hb,mul_right_comm (prodI (a + d) k),ha]
    ring
  rcases lt_trichotomy a b with h' | h' | h'
  · exact ((ordered h' hd hk).ne h).elim
  · exact h'
  · exact ((ordered h' hd hk).ne h.symm).elim

theorem residue_unique {a b d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hr : a ≡ b [MOD Nat.lcmUpto (k - 1)])
    (ha : lcmInterval (a + d) k = lcmInterval a k)
    (hb : lcmInterval (b + d) k = lcmInterval b k) : a = b := by
  apply start_unique hd hk (coef_pos a (a + d) k) ((exact_ratio _ _ _).mp ha)
  unfold coef
  rw [periodic hr,periodic (hr.add_right d)]
  exact (exact_ratio _ _ _).mp hb

end Erdos677.Period
