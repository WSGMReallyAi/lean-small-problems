module

public import LeanSmallProblems.Erdos677.AllHeights
public import LeanSmallProblems.Erdos677.ExactPeriod

/-!
# 文献给出的起点界与整表求解

Kapre 推论 2 的下界和 Wang 定理 3.5 的对数上界都是显式参数。
本文件不假定这些外部输入已在本库证明。出处见 notes/erdos677-literature.md。
-/

@[expose] public section
namespace Erdos677.Literature
open Finset Erdos677.Height Signal Period Packets
open scoped Nat

variable {m n k N : ℕ}

lemma consecutive (a k : ℕ) : ∏ i ∈ Ioc 0 k, (a + i) = prodI a k := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    have hi := Ioc_add_succ 0 k
    simp only [zero_add] at hi
    rw [hi,prod_insert (by simp),ih,prodI,add_assoc]

/-- 知道右起点的线性下界就能得到总量的指数下界。 -/
theorem mass_from_height {c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c)
    (hm : 2 * c * k ≤ m + k) (he : lcmInterval m k = lcmInterval n k) :
    3 * k * c ^ k ≤ Signal.total m n k := by
  have hh : c ^ k * (2*k).choose k ≤ (m+k).choose k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    rw [mul_left_comm, two_mul,← prodI_eq_factorial_mul_choose,← prodI_eq_factorial_mul_choose,
      ← consecutive,← consecutive]
    have hp : ∏ i ∈ Ioc 0 k, c * (k+i) ≤ ∏ i ∈ Ioc 0 k, (m+i) := by
      apply Finset.prod_le_prod
      intro i hi
      have hv := (mem_Ioc.mp hi).2
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hc
      nlinarith [Nat.mul_le_mul_left r hv]
    simpa only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero] using hp
  have hl := scaled_lcm (show 0 < k by omega) (c := 3) (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.lcmUpto_pos k)
  rw [Signal.total,full_mass,← he,Nat.gcd_self]
  calc
    _ = k * (c ^ k * (3 * Nat.lcmUpto k)) := by ring
    _ ≤ k * (m+k).choose k :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hl).trans hh)
    _ ≤ _ := choose_floor (by omega) m

/-- 只在使用时提交相应外部下界。 -/
def separation (k : ℕ) := ∀ m n : ℕ, n + k ≤ m → lcmInterval m k = lcmInterval n k →
  179 * k + 10 ≤ m

theorem high_only (hk : 0 < k) (hm : n + k ≤ m) (hs : separation k) :
    lcmInterval m k = lcmInterval n k ↔
      179 * k + 10 ≤ m ∧ 3 * k * 90 ^ k ≤ Signal.total m n k ∧
      allFit m n k ∧ (m + 1) ^ k ≤ limit k (Signal.total m n k) := by
  constructor
  · intro he
    have ht := hs m n hm he
    have h₃ := (left_start hk hm he).1
    exact ⟨ht,mass_from_height (by omega) (by decide) (by omega) he,
      (high hk hm (by omega)).mp he⟩
  rintro ⟨ht,_,hh⟩
  exact (high hk hm (by omega)).mpr hh

def logBound (k N : ℕ) := ∀ m n : ℕ, n + k ≤ m → lcmInterval m k = lcmInterval n k →
  Real.log (m : ℝ) < 2 * (N : ℝ)

/-- 将对数高度界变为严格的整数截止值，无需对浮点数取整。 -/
theorem cutoff (hm : 0 < m) (hl : Real.log (m : ℝ) < 2 * (N : ℝ)) : m < 8 ^ N := by
  have h : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hh : (m : ℝ) < (8 : ℝ) ^ N := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,mul_comm]
    exact hl.trans_le (mul_le_mul_of_nonneg_right h.le (by positivity))
  exact_mod_cast hh

theorem solve_all (hk : 0 < k) (hl : logBound k N) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (m,n) ∈ solve k (8 ^ N) P ↔
      n + k ≤ m ∧ lcmInterval m k = lcmInterval n k ∧ P m n := by
  rw [solve_iff hk]
  refine ⟨And.right,fun h ↦ ⟨?_,h⟩⟩
  have hm := h.1
  exact cutoff (by omega) (hl _ _ hm h.2.1)

theorem anchor_all (hk : 0 < k) (hl : logBound k N) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) : anchored m n k (8 ^ N) := by
  have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide,hk⟩
  have hh := cutoff (by omega : 0 < m) (hl m n hm he)
  refine ⟨1,hi,1,hi,?_⟩
  have hd : restRow m n k 1 1 ∣ rows m n k 1 := by
    unfold rows restRow
    rw [← prod_erase_mul _ _ hi]
    exact dvd_mul_right _ _
  have hx : rows m n k 1 ∣ m + 1 := (edges he hi).1 ▸ dvd_mul_left _ _
  exact (Nat.le_of_dvd (Nat.succ_pos _) (hd.trans hx)).trans hh

/-- Wang 的式 (6) 中的指数。这里只作符号使用。 -/
def exponent (k : ℕ) := (15 * k) ^ (4 * 10 ^ 16 : ℕ)

/-- 分开记录小长度排除、分离界及对数高度界，避免将文献输入当作库中定理。 -/
theorem combined
    (small : ∀ j : ℕ, 0 < j → j ≤ 6 → ∀ x y : ℕ, y + j ≤ x →
      lcmInterval x j ≠ lcmInterval y j)
    (lower : ∀ j : ℕ, 7 ≤ j → separation j)
    (upper : ∀ j : ℕ, 7 ≤ j → logBound j (exponent j))
    (hk : 0 < k) (hm : n + k ≤ m) :
    lcmInterval m k = lcmInterval n k ↔
      7 ≤ k ∧ 179 * k + 10 ≤ m ∧ m < 8 ^ exponent k ∧
      3 * k * 90 ^ k ≤ Signal.total m n k ∧ allFit m n k ∧
      (m + 1) ^ k ≤ limit k (Signal.total m n k) := by
  constructor
  · intro he
    have hj : 7 ≤ k := by
      by_contra! h
      exact small k hk (by omega) m n hm he
    obtain ⟨ht,hw⟩ := (high_only hk hm (lower k hj)).mp he
    exact ⟨hj,ht,cutoff (by omega) (upper k hj m n hm he),hw⟩
  rintro ⟨_,ht,_,_,hh⟩
  exact (high hk hm (by omega)).mpr hh

end Erdos677.Literature
