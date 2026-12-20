module

public import LeanSmallProblems.Erdos677.Threshold

/-!
# Erdős 677 从保留下来的格子判定相等

未通过全部同余的格子也保留其通过的素数幂。允许任意删除，
只须在相等假设下控制删去部分的乘积。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period
open scoped Nat

def evidence (m n k : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  coef n m k < coef m n k ∧
  coef m n k * prodI m k ≤ (k - 1)! * Overlap.mass m n k S *
    score m n k S (coef n m k) (coef m n k)

theorem evidence_imp {m n k : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m) (h : evidence m n k S) :
    lcmInterval m k = lcmInterval n k := by
  have ht : 0 < total m n k := prod_pos (fun _ hz ↦ packet_pos _ _ _ hz)
  have hb : Overlap.mass m n k S ≤ total m n k :=
    Nat.le_of_dvd ht (prod_dvd_prod_of_subset _ _ _ hs)
  apply (exact_ratio m n k).mpr
  exact lift_score hs hk hm h.1
    (h.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)))

private lemma shrink {F L P W D J B : ℕ} (hp : 0 < P)
    (hh : P ≤ F * (W * D) * L) (hd : D ≤ J) (hu : F * L ^ 2 * B * J ^ 2 ≤ P) :
    B * P ≤ F * W * W := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    P * (B * P) = B * P ^ 2 := by ring
    _ ≤ B * (F * (W * J) * L) ^ 2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (hh.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)))) _)
    _ = (F * L ^ 2 * B * J ^ 2) * (F * W * W) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hu

/-- 右侧只查询保留的格子，J 只需在假设相等时控制删去的部分。 -/
theorem erase_iff {m n k J : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m)
    (hd : lcmInterval m k = lcmInterval n k → Overlap.mass m n k (grid k \ S) ≤ J)
    (hu : (k - 1)! * (Nat.lcmUpto k) ^ 2 * coef m n k * J ^ 2 ≤ prodI m k) :
    lcmInterval m k = lcmInterval n k ↔ evidence m n k S := by
  refine ⟨fun he ↦ ⟨strict hk hm he,?_⟩,evidence_imp hs hk hm⟩
  rw [score_full (whole hs ((exact_ratio m n k).mp he))]
  have ht := large_of_eq hk he
  unfold large total at ht
  rw [← Overlap.apart (t := S),inter_eq_right.mpr hs,mul_comm (Overlap.mass _ _ _ _)] at ht
  have hp : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  exact shrink hp ht (hd he) hu

theorem coef_le {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m) :
    coef m n k ≤ Nat.lcmUpto k := by
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  exact ((dvd_mul_left _ _).trans hd).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

theorem erase_uniform {m n k J : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m)
    (hd : lcmInterval m k = lcmInterval n k → Overlap.mass m n k (grid k \ S) ≤ J)
    (hu : (k - 1)! * (Nat.lcmUpto k) ^ 3 * J ^ 2 ≤ (m + 1) ^ k) :
    lcmInterval m k = lcmInterval n k ↔ evidence m n k S := by
  apply erase_iff hs hk hm hd
  apply le_trans _ (hu.trans (pow_le_prodI m k))
  rw [pow_succ (Nat.lcmUpto k) 2,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (coef_le hk hm))

/-- 整张表时，一个线性高度门槛就足够。 -/
theorem grid_iff {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hu : 64 * k ≤ m + 1) :
    lcmInterval m k = lcmInterval n k ↔ evidence m n k (grid k) := by
  apply erase_uniform Subset.rfl hk hm (J := 1) (by simp [Overlap.mass])
  rw [one_pow,mul_one]
  have h₁ := (Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)
  have h₂ := Nat.pow_le_pow_left (lcmUpto_le_four_pow k) 3
  rw [← pow_mul,mul_comm k, pow_mul] at h₂
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num; omega) _

end Erdos677.Signal
