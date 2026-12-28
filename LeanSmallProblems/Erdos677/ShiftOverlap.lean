module

public import LeanSmallProblems.Erdos677.ShiftAnchor
public import LeanSmallProblems.Erdos677.ShiftRoot
public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 只换一个端点的等值区间与固定间距的反射

相邻起点的两个区间同值恰当两端点都整除 L_k。反射第一段后，
任意高度、任意精度都可保持真实损耗和全部预指定镜像读数，
但对应的正起点乘积等式在 d ≥ 2k² 时无解。
-/

@[expose] public section
namespace Erdos677.ShiftOverlap
open Finset Period SpectrumBlock SpectrumGrowth MirrorCost

variable {a k d x q : ℕ}

theorem adjacent (hk : 0 < k) (a : ℕ) :
    lcmInterval a k = lcmInterval (a + 1) k ↔
      a + 1 ∣ Nat.lcmUpto k ∧ a + 1 + k ∣ Nat.lcmUpto k := by
  have h : a + 1 < a + 1 + k := by omega
  have hl := shift_left (by omega : 0 < a + 1) h
  have hr := shift_right (by omega : 0 < a + 1) h
  rw [show a + 1 + k - (a + 1) = k by omega] at hl hr
  rw [show a + 1 + k - 1 = a + k by omega] at hr
  rw [← SpectrumBlock.convert,← SpectrumBlock.convert,← hl,← hr]
  constructor
  · intro he
    rw [he]
    exact ⟨he ▸ entry le_rfl (by omega),entry (by omega) le_rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply Nat.dvd_antisymm <;> apply all_dvd.mpr
    · intro t ht hu
      rcases ht.eq_or_lt with rfl|hp
      · exact h₁
      exact entry hp (by omega)
    · intro t ht hu
      rcases hu.eq_or_lt with rfl|hp
      · exact h₂
      exact entry (by omega) (by omega)

theorem loss_step (a k : ℕ) (he : lcmInterval a k = lcmInterval (a + 1) k) :
    loss (a + 1) k * (a + 1) = loss a k * (a + 1 + k) := by
  have ht : prodI a (k + 1) = (a + 1) * prodI (a + 1) k := by
    rw [← prod_Ioc_eq_prodI,← prod_Ioc_eq_prodI,prod_Ioc_eq_prod_range,
      prod_Ioc_eq_prod_range,prod_range_succ']
    simp only [add_zero]
    rw [mul_comm]
    congr 1
    apply prod_congr rfl
    intros
    omega
  rw [prodI,show a + k + 1 = a + 1 + k by omega,← recover,← recover,he] at ht
  apply mul_right_cancel₀ (lcmInterval_pos (a + 1) k).ne'
  linear_combination -ht

def ratio (n k d x : ℕ) :=
  loss (n + d) k * x = loss n k * (x + k)

theorem real (hk : 3 ≤ k) (hd : d = 2 * x + k) (hu : 2 * k ^ 2 ≤ d) (n : ℕ) :
    prodI (n + d) k * x ≠ prodI n k * (x + k) :=
  ShiftRoot.exclude (a := 1) (b := 1) hk (by omega) one_pos one_pos
    (by rw [Nat.add_sub_cancel_left,hd]; ring) (by simpa using hu) n

theorem separate (hk : 3 ≤ k) (hd : d = 2 * x + k) (hu : 2 * k ^ 2 ≤ d)
    (n : ℕ) (hr : ratio n k d x) : lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro he
  apply real hk hd hu n
  unfold ratio at hr
  rw [← recover,← recover,he,mul_right_comm,hr,mul_right_comm]

theorem local_data (hk : 0 < k) (hev : Even k) (hx : 0 < x) (hd : d = 2 * x + k)
    (hl : x ∣ Nat.lcmUpto k) (hr : x + k ∣ Nat.lcmUpto k)
    (hq : 0 < q) (H : ℕ) :
    let M := lcmInterval (x - 1) k
    ∃ n, H ≤ n ∧ q ∣ n + x + k ∧ ratio n k d x ∧
      lcmInterval n k ≡ M [MOD M * q] ∧ lcmInterval (n + d) k ≡ M [MOD M * q] ∧
      prodI (n + d) k * x ≡ prodI n k * (x + k) [MOD (loss x k * x * M) * q] ∧
      ∀ p, Nat.Prime p → p ∣ q → ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i := by
  have hc := (adjacent hk (x - 1)).mpr (by rw [Nat.sub_add_cancel hx]; exact ⟨hl,hr⟩)
  have ht := loss_step _ _ hc
  rw [Nat.sub_add_cancel hx] at hc ht
  obtain ⟨n,hn,h₀,h₁,h₂,h₃,h₄,h₅⟩ := ShiftAnchor.all hk hev (by omega : d = x - 1 + x + k + 1)
    hc hq H
  rw [show n + (x - 1) + k + 1 = n + x + k by omega] at h₀
  refine ⟨n,hn,h₀,by unfold ratio; rw [h₁,h₂]; exact ht,h₃,h₄,?_,h₅⟩
  rw [← recover,← recover,h₁,h₂,
    mul_right_comm (loss x k) (lcmInterval (n + d) k),
    mul_right_comm (loss (x - 1) k),← ht,mul_assoc (loss x k * x) (lcmInterval (x - 1) k)]
  exact (h₄.trans h₃.symm).mul_left' _

end Erdos677.ShiftOverlap
