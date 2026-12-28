module

public import LeanSmallProblems.Erdos677.QuotientRead
public import LeanSmallProblems.Erdos677.Signal

/-!
# 混合节点与重复节点的信息比较

任意有符号距离族允许重复取点时，同一阶的全体混合检验可由各点的纯检验恢复。
在完整的连续区间上，降阶还可用每个新增因子都整除区间最小公倍数这一事实。
-/

@[expose] public section
namespace Erdos677.QuotientMix
open QuotientRead QuotientBudget Finset
open scoped Nat

variable {m n k r s : ℕ}

theorem tensor (a z : ℤ) (xs : List ℤ) (r : ℕ)
    (h : ∀ x ∈ xs, a * x ^ r ∣ z) : a ^ xs.length * xs.prod ^ r ∣ z ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := mul_dvd_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
    rw [List.prod_cons,List.length_cons,mul_pow,pow_succ',pow_succ' z]
    convert hh using 1
    ring

theorem diagonal (m n k r : ℕ) (hr : r ≠ 0) (S : Set ℤ) :
    (∀ x ∈ S, passes m n k (List.replicate r x)) ↔
    ∀ xs : List ℤ, xs.length = r → (∀ x ∈ xs, x ∈ S) → passes m n k xs := by
  constructor
  · intro h xs hl hs
    rw [criterion,hl,← Int.pow_dvd_pow_iff hr,mul_pow]
    have hh := tensor (k ! : ℤ) ((scale k r : ℤ) * mass m n k * delta m n k) xs r
      (fun x hx => by
        simpa only [List.length_replicate,List.prod_replicate] using
          (QuotientRead.criterion _ _ _ _).mp (h x (hs x hx)))
    rwa [hl] at hh
  intro h x hx
  exact h _ (List.length_replicate ..) fun y hy => (List.mem_replicate.mp hy).2.symm ▸ hx

def total (m n k r : ℕ) := scale k r * mass m n k * (delta m n k).natAbs

theorem full (hk : 0 < k) :
    (∀ x ∈ Ioc m (m + k), row m n k r x) ↔
    k ! * lcmInterval m k ^ r ∣ total m n k r := by
  have he (x : ℕ) : row m n k r x ↔ k ! * x ^ r ∣ total m n k r := by
    rw [at_row,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
      Int.natAbs_natCast,total]
  simp only [he]
  constructor
  · intro h
    have hd : k ! ∣ total m n k r :=
      (dvd_mul_right _ _).trans (h (m+k) (mem_Ioc.mpr (by omega)))
    rw [← Nat.dvd_div_iff_mul_dvd hd]
    exact all_powers fun x hx => (Nat.dvd_div_iff_mul_dvd hd).mpr (h x hx)
  intro h x hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  exact (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (dvd_lcmInterval hl hu) r)).trans h

theorem drop (hk : 0 < k) (h : ∀ x ∈ Ioc m (m + k), row m n k (r + 1) x) :
    ∀ x ∈ Ioc m (m + k), row m n k r x := by
  rw [full hk] at h ⊢
  apply Nat.dvd_of_mul_dvd_mul_right (lcmInterval_pos m k)
  rw [mul_assoc,← pow_succ]
  apply h.trans
  have hd : Nat.lcmUpto (k / (r + 1)) ∣ lcmInterval m k := by
    apply dvd_trans _ (Signal.base_dvd m k)
    rw [← lcmInterval_zero_eq_lcmUpto,← lcmInterval_zero_eq_lcmUpto]
    exact Packets.prefix_dvd (Nat.div_le_self _ _) dvd_rfl
  unfold total
  rw [scale,mul_right_comm _ (Nat.lcmUpto _),mul_right_comm _ (Nat.lcmUpto _)]
  exact Nat.mul_dvd_mul_left _ hd

theorem lower (hk : 0 < k) (hs : s ≤ r) (h : ∀ x ∈ Ioc m (m + k), row m n k r x) :
    ∀ x ∈ Ioc m (m + k), row m n k s x := by
  induction hs with
  | refl => exact h
  | step _ ih => exact ih (drop hk h)

end Erdos677.QuotientMix
