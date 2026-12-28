module

public import LeanSmallProblems.Erdos677.QuotientDecision

/-!
# 同一组节点可以恢复不同长度区间的最小公倍数

所有区间共用一个分母。单点读数自动整除损耗，余数为目标值乘这个公共分母。
-/

@[expose] public section
namespace Erdos677.QuotientCode
open Finset QuotientBudget QuotientJet Period
open scoped Nat

variable {m k t j r y : ℕ}

theorem mono (hj : j ≤ k) (r : ℕ) : scale j r ∣ scale k r := by
  induction r with
  | zero => simp [scale]
  | succ r ih =>
    rw [scale,scale]
    exact mul_dvd_mul ih (Nat.lcmUpto_dvd_lcmUpto (Nat.div_le_div_right hj))

def raw (k r t j x : ℕ) : ℤ :=
  scale k r * sample t j (List.replicate r (x : ℤ))

def code (k r t j x : ℕ) : ℤ := raw k r t j x / loss t j

theorem lift (hj : j ≤ k) (r t x : ℕ) :
    ∃ z : ℤ, raw k r t j x = (loss t j : ℤ) *
      ((scale k r : ℤ) * lcmInterval t j - (x : ℤ) ^ r * z) := by
  have hd : loss t j ∣ j ! := by
    by_cases hz : j = 0
    · simp [hz,loss]
    exact (Alignment.loss_dvd (Nat.pos_of_ne_zero hz) t).trans
      (Nat.factorial_dvd_factorial (Nat.sub_le j 1))
  have hh := test t j (List.replicate r (x : ℤ))
  rw [List.length_replicate,List.prod_replicate,at_nat,← recover,Nat.cast_mul] at hh
  obtain ⟨z,hz⟩ := (mul_dvd_mul_right (Nat.cast_dvd_cast (α := ℤ) hd) ((x : ℤ)^r)).trans
    (hh.trans (mul_dvd_mul_right (Nat.cast_dvd_cast (α := ℤ) (mono hj r)) _))
  refine ⟨z,?_⟩
  unfold raw
  linear_combination -hz

theorem local_value (hj : j ≤ k) (r t x : ℕ) :
    (loss t j : ℤ) ∣ raw k r t j x ∧
    code k r t j x ≡ ↑(scale k r * lcmInterval t j) [ZMOD ↑(x ^ r)] := by
  obtain ⟨z,hz⟩ := lift hj r t x
  have hp : (loss t j : ℤ) ≠ 0 := by exact_mod_cast (loss_pos t j).ne'
  rw [code,hz,Int.mul_ediv_cancel_left _ hp,Int.modEq_iff_dvd,Nat.cast_pow,Nat.cast_mul,
    sub_sub_cancel]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem joint (hj : j ≤ k) (m r t y : ℕ) :
    (∀ x ∈ Ioc m (m + k), code k r t j x ≡ (y : ℤ) [ZMOD ↑(x ^ r)]) ↔
      scale k r * lcmInterval t j ≡ y [MOD lcmInterval m k ^ r] := by
  constructor
  · intro h
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    apply QuotientRead.all_powers
    intro x hx
    have ht := (local_value hj r t x).2.symm.trans (h x hx)
    rwa [Int.modEq_iff_dvd,Int.natCast_dvd] at ht
  intro h x hx
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
  exact (local_value hj r t x).2.trans (Int.natCast_modEq_iff.mpr
    (h.of_dvd (pow_dvd_pow_of_dvd (dvd_lcmInterval ha hb) _)))

def inside (m k t j : ℕ) := j ≤ k ∧ (t + j ≤ m ∨ m ≤ t ∧ t + j ≤ m + k)

theorem bound (hk : 0 < k) (hm : k ≤ m) (ht : inside m k t j) :
    scale k 3 * lcmInterval t j < lcmInterval m k ^ 3 := by
  obtain ⟨u,hu,hl,hr⟩ : ∃ u, (u + k ≤ m ∨ u = m) ∧ u ≤ t ∧ t + j ≤ u + k := by
    rcases ht with ⟨hj,h|⟨ha,hb⟩⟩
    · exact ⟨min t (m-k),by omega,by omega,by omega⟩
    exact ⟨m,.inr rfl,ha,hb⟩
  have hd : lcmInterval t j ∣ lcmInterval u k := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    exact dvd_lcmInterval (hl.trans_lt ha) (hb.trans hr)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmInterval_pos _ _) hd))
  rcases hu with h|rfl
  · exact QuotientCube.left hk h
  exact QuotientCube.right hk hm

theorem recover (hk : 0 < k) (hm : k ≤ m) (ht : inside m k t j)
    (hy : y < lcmInterval m k ^ 3) :
    (∀ x ∈ Ioc m (m + k), code k 3 t j x ≡ (y : ℤ) [ZMOD ↑(x ^ 3)]) ↔
    y = scale k 3 * lcmInterval t j := by
  rw [joint ht.1]
  exact ⟨fun h => (h.eq_of_lt_of_lt (bound hk hm ht) hy).symm,by rintro rfl; rfl⟩

theorem compare {u l : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (ht : inside m k t j) (hu : inside m k u l) :
    (∀ x ∈ Ioc m (m + k), code k 3 t j x ≡ code k 3 u l x [ZMOD ↑(x ^ 3)]) ↔
    lcmInterval t j = lcmInterval u l := by
  constructor
  · intro h
    have he := (recover hk hm ht (bound hk hm hu)).mp
      fun x hx => (h x hx).trans (local_value hu.1 3 u x).2
    exact Nat.eq_of_mul_eq_mul_left (pos k 3) he.symm
  intro h x _
  have hv := (local_value ht.1 3 t x).2
  rw [h] at hv
  exact hv.trans (local_value hu.1 3 u x).2.symm

end Erdos677.QuotientCode
