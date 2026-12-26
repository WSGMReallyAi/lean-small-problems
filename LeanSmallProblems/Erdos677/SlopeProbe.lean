module

public import LeanSmallProblems.Erdos677.AuxBound
public import LeanSmallProblems.Erdos677.Literature

/-!
# 从周期系数预测必须落入比值区间的有理数

区间传递本身无外部假设。最后一条把 Kapre 推论 2 的小分数排除
明确列为前提，不假定外部计算已有 Lean 验证。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Period Signal Deficit Erdos677.Height Literature

variable {m n k s t A B : ℕ}

def near (m k A B s t : ℕ) :=
  B * (t * (m + 1)) ^ k ≤ A * (s * (m + k)) ^ k ∧
  A * (s * (m + 1)) ^ k ≤ B * (t * (m + k)) ^ k

def inside (m n k s t : ℕ) :=
  t * (m + 1) ≤ s * (n + k) ∧ s * (n + 1) ≤ t * (m + k)

private lemma compare {a b u v : ℕ} (hk : 0 < k)
    (h : ∀ i ∈ Ioc 0 k, u * (a + i) < v * (b + i)) :
    u^k * prodI a k < v^k * prodI b k := by
  have aux (S : Finset ℕ) (hs : S.Nonempty) (hh : S ⊆ Ioc 0 k) :
      (∏ i ∈ S, u * (a+i)) < ∏ i ∈ S, v * (b+i) := by
    obtain ⟨i,hi⟩ := hs
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun j ↦ v*(b+j)) hi]
    apply (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun j hj ↦
      (h j (hh (mem_erase.mp hj).2)).le))).trans_lt
    exact Nat.mul_lt_mul_of_pos_right (h i (hh hi)) (prod_pos fun j hj ↦
      (Nat.zero_le _).trans_lt (h j (hh (mem_erase.mp hj).2)))
  have h' := aux _ ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩ Subset.rfl
  simpa only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive] using h'

/-- 两个截点独立选择，可保留方向区间两侧的余量。 -/
theorem locate_between {L U : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (ha : 0 < A)
    (hp : prodI m k * A = prodI n k * B)
    (hn : B * L ^ k ≤ A * (s * (m + k)) ^ k ∧ A * (s * (m + 1)) ^ k ≤ B * U ^ k) :
    L ≤ s * (n + k) ∧ s * (n + 1) ≤ U := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ m)
  constructor
  · by_contra! h
    have he : (s*(m+k))^k * prodI n k < L^k * prodI m k := by
      apply compare hk
      intro i hi
      obtain ⟨hi,hk'⟩ := mem_Ioc.mp hi
      have hh : (m+k)*(n+i) ≤ (n+k)*(m+i) := by
        rw [hr]
        nlinarith [Nat.mul_le_mul_left r hk']
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (by omega : 0 < m+i))
      simpa only [mul_assoc] using Nat.mul_le_mul_left s hh
    have hl := Nat.mul_lt_mul_of_pos_left he ha
    apply hl.not_ge
    calc
      _ = prodI n k * (B * L^k) := by
        rw [← mul_assoc (prodI n k),← hp]; ring
      _ ≤ _ := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (prodI n k) hn.1
  · by_contra! h
    have he : U^k * prodI m k < (s*(m+1))^k * prodI n k := by
      apply compare hk
      intro i hi
      obtain ⟨hi,hk'⟩ := mem_Ioc.mp hi
      have hh : (n+1)*(m+i) ≤ (m+1)*(n+i) := by
        rw [hr]
        nlinarith [Nat.mul_le_mul_left r (show 1 ≤ i by omega)]
      apply (Nat.mul_lt_mul_of_pos_right h (show 0 < m+i by omega)).trans_le
      simpa only [mul_assoc] using Nat.mul_le_mul_left s hh
    have hl := Nat.mul_lt_mul_of_pos_left he ha
    apply hl.not_ge
    calc
      _ = prodI n k * (A * (s*(m+1))^k) := by ring
      _ ≤ prodI n k * (B * U^k) := Nat.mul_le_mul_left _ hn.2
      _ = _ := by rw [← mul_assoc,← hp]; ring

theorem locate (hk : 0 < k) (hm : n + k ≤ m) (ha : 0 < A)
    (hp : prodI m k * A = prodI n k * B) (hn : near m k A B s t) :
    inside m n k s t :=
  locate_between hk hm ha hp hn

/-- 任意已知被排除的方向均可使用，不要求分数足够小。 -/
theorem avoid (hk : 0 < k) (hm : n + k ≤ m)
    (hn : near m k (coef n m k) (coef m n k) s t)
    (hu : lcmInterval m k = lcmInterval n k → ¬ inside m n k s t) :
    lcmInterval m k ≠ lcmInterval n k :=
  fun he ↦ hu he (locate hk hm (coef_pos _ _ _) ((exact_ratio m n k).mp he) hn)

/-- Kapre 推论 2 中涉及分数的部分。此处是外部输入。 -/
def kapreSlopes (k : ℕ) :=
  ∀ m n s t : ℕ, n + k ≤ m → lcmInterval m k = lcmInterval n k →
    0 < t → t < s → s.Coprime t → inside m n k s t →
      19 ≤ s + t ∧ 10 ≤ s ∧ 5 ≤ t

theorem slope_certificate (hk : 2 ≤ k) (hm : n + k < m) (ht : 0 < t)
    (hst : t < s) (hc : s.Coprime t) (hs : s + t ≤ 18 ∨ s ≤ 9 ∨ t ≤ 4)
    (hn : near m k (coef n m k) (coef m n k) s t)
    (hK : kapreSlopes k) (hl : large m n k) (hh : 168 * k ≤ m + 1) :
    ∃ C D, C.Coprime D ∧ ∀ S ⊆ grid k, Overlap.mass m n k (grid k \ S) ≤ 7 ^ k →
      certificate m n k C D S := by
  have hu := avoid (by omega) hm.le hn (fun he hi ↦ by
    have := hK m n s t hm.le he ht hst hc hi
    omega)
  obtain ⟨C,D,hp,hd⟩ := reduced m n k
  have hb := strong_bound (c := 7) (by omega) hm.le hp hd hl (by omega)
  exact ⟨C,D,hd,fun _ h₁ h₂ ↦ (robust hm hp hd hb h₁ h₂).mpr hu⟩

end Erdos677.Auxiliary
