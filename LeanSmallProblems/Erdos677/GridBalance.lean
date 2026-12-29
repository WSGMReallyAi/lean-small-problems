module

public import LeanSmallProblems.Erdos677.Grid

/-!
# 等距方格上与二阶差分交换的零一矩阵

给定交换方程，第一行决定整个矩阵。若元素只能是 0 或 1，第一行在
去掉两端后为常数。最后两个引理控制未达重数上界的因子所能得到的增益。
-/

@[expose] public section
namespace Erdos677.GridBalance

noncomputable def weight (k i : ℕ) : ℝ := i * ((k : ℝ) - i)

noncomputable def lap (k i : ℕ) (f : ℕ → ℝ) :=
  weight k i * (f (i + 1) - f i) + weight k (i - 1) * (f (i - 1) - f i)

def commutes (k : ℕ) (A : ℕ → ℕ → ℝ) :=
  ∀ i, 1 ≤ i → i ≤ k → ∀ j, 1 ≤ j → j ≤ k →
    lap k i (fun r => A r j) = lap k j (A i)

def bit (a : ℝ) : Prop := a = 0 ∨ a = 1

variable {k i j : ℕ} {A B : ℕ → ℕ → ℝ}

lemma edge (hi : 2 ≤ i) (hk : i + 2 ≤ k) : weight k 1 < weight k i := by
  have hl : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hr : (i:ℝ) + 2 ≤ k := by exact_mod_cast hk
  simp only [weight,Nat.cast_one,one_mul]
  nlinarith [mul_pos (show (0:ℝ) < i - 1 by linarith)
    (show (0:ℝ) < k - i - 1 by linarith)]

lemma jump {a b c d u v w : ℝ} (ha : bit a) (hb : bit b) (hc : bit c) (hd : bit d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u < w)
    (he : u * (d - b) = v * (a - b) + w * (c - b)) : b = c := by
  have h₁ : 0 ≤ v * a ∧ v * a ≤ v := by rcases ha with h | h <;> simp [h,hv]
  have h₂ : 0 ≤ u * d ∧ u * d ≤ u := by rcases hd with h | h <;> simp [h,hu]
  rcases hb with h | h <;> rcases hc with h' | h' <;> rw [h,h'] at he ⊢ <;> linarith

theorem first (h : commutes k A) (hb : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → bit (A i j))
    (hj : 2 ≤ j) (hk : j + 2 ≤ k) : A 1 j = A 1 (j + 1) := by
  have he := h 1 le_rfl (by omega) j (by omega) (by omega)
  simp only [lap,Nat.sub_self,show weight k 0 = 0 by simp [weight],zero_mul,add_zero] at he
  rw [add_comm (weight k j * _)] at he
  have hw (i : ℕ) (hi : i ≤ k) : 0 ≤ weight k i :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hi))
  exact jump (hb 1 (j-1) le_rfl (by omega) (by omega) (by omega))
    (hb 1 j le_rfl (by omega) (by omega) (by omega))
    (hb 1 (j+1) le_rfl (by omega) (by omega) (by omega))
    (hb 2 j (by decide) (by omega) (by omega) (by omega))
    (hw 1 (by omega)) (hw (j - 1) (by omega)) (edge hj hk) he

lemma same {f g : ℕ → ℝ} (hj : 1 ≤ j) (hk : j ≤ k)
    (h : ∀ j, 1 ≤ j → j ≤ k → f j = g j) : lap k j f = lap k j g := by
  unfold lap
  rw [h j hj hk]
  congr 1
  · by_cases he : j = k
    · subst j
      simp [weight]
    rw [h _ (by omega) (by omega)]
  · by_cases he : j = 1
    · subst j
      simp [weight]
    rw [h _ (by omega) (by omega)]

theorem unique (ha : commutes k A) (hb : commutes k B)
    (h : ∀ j, 1 ≤ j → j ≤ k → A 1 j = B 1 j) (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) :
    ∀ j, 1 ≤ j → j ≤ k → A i j = B i j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : i = 1
    · rwa [he]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h₁ := ih l (by omega) (by omega) (by omega)
    intro j hj hj'
    have heq := (ha l (by omega) (by omega) j hj hj').trans
      ((same hj hj' h₁).trans (hb l (by omega) (by omega) j hj hj').symm)
    have hw : weight k l ≠ 0 := (mul_pos (show (0:ℝ) < l by exact_mod_cast (by omega : 0 < l))
      (sub_pos.mpr (by exact_mod_cast (by omega : l < k)))).ne'
    simp only [lap,h₁ j hj hj'] at heq
    suffices A (l+1) j - B l j = B (l+1) j - B l j from sub_left_inj.mp this
    apply mul_left_cancel₀ hw
    by_cases hz : l = 1
    · subst l
      simpa only [Nat.sub_self,show weight k 0 = 0 by simp [weight],zero_mul,add_zero] using heq
    rw [ih (l-1) (by omega) (by omega) (by omega) j hj hj'] at heq
    exact add_right_cancel heq

/-- 若平方偏差至多 Cτ，柯西不等式给出的净收益至多 Cs²/4。 -/
theorem gain {z s C τ : ℝ} (ht : 0 < τ) (h : z ^ 2 ≤ C * s ^ 2 * τ) :
    4 * (z - τ) ≤ C * s ^ 2 := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith [sq_nonneg (z - 2 * τ)]

theorem degree {z s C τ K d : ℝ} (ht : 0 < τ) (h : z ^ 2 ≤ C * s ^ 2 * τ)
    (hm : 1 ≤ K * d * τ) (hd : 0 < K * d) (hz : τ < z) :
    1 < K * d * (C * s ^ 2) := by
  have h₁ : τ < C * s ^ 2 := by
    apply lt_of_mul_lt_mul_right _ ht.le
    nlinarith
  exact hm.trans_lt (mul_lt_mul_of_pos_left h₁ hd)

end Erdos677.GridBalance
