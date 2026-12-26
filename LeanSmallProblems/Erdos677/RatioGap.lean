module

public import LeanSmallProblems.Erdos677.Literature

/-!
# 连续乘积之比固定时，中心分数的严格单调性和间距

反向配对把乘积平方写为一族中心平方减偏移平方的乘积。
同一长度、同一连续乘积比的两组起点共享全部偏移，因而可比较中心分数。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset Literature

variable {m n m' n' k i : ℕ}

def center (a k : ℕ) := 2 * a + k + 1

private def pair (a k i : ℕ) := 4 * (a+i) * (a + (k+1-i))

private def offset (k i : ℕ) := (Nat.dist i (k+1-i))^2

private lemma pair_pos (a : ℕ) (hi : i ∈ Ioc 0 k) : 0 < pair a k i := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hv : 0 < k+1-i := by omega
  unfold pair
  positivity

private lemma pair_eq (a : ℕ) (hi : i ∈ Ioc 0 k) :
    pair a k i + offset k i = center a k ^ 2 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have he : center a k = (a+i)+(a+(k+1-i)) := by unfold center; omega
  unfold pair offset
  rw [he]
  let x := a + i
  let y := a + (k+1-i)
  let d := Nat.dist i (k+1-i)
  change 4*x*y + d^2 = (x+y)^2
  have hd : x + d = y ∨ y + d = x := by unfold x y d Nat.dist; omega
  rcases hd with h|h
  · rw [← h]; ring
  · rw [← h]; ring

private lemma offset_le (hi : i ∈ Ioc 0 k) : offset k i ≤ (k - 1)^2 := by
  rw [mem_Ioc] at hi
  exact Nat.pow_le_pow_left (show Nat.dist i (k+1-i) ≤ k-1 by unfold Nat.dist; omega) _

private lemma pair_prod (a k : ℕ) :
    ∏ i ∈ Ioc 0 k, pair a k i = 4 ^ k * prodI a k ^ 2 := by
  have hr : ∏ i ∈ Ioc 0 k, (a + (k+1-i)) = ∏ i ∈ Ioc 0 k, (a+i) := by
    apply prod_bij (fun i _ ↦ k+1-i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi j hj
      rw [mem_Ioc] at hi hj
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨k+1-i,mem_Ioc.mpr (by omega),by omega⟩
    · intros; rfl
  unfold pair
  rw [prod_mul_distrib,hr,prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive]
  ring

private lemma paired_eq
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    (∏ i ∈ Ioc 0 k, pair m k i * pair n' k i) =
      ∏ i ∈ Ioc 0 k, pair m' k i * pair n k i := by
  simp only [prod_mul_distrib,pair_prod]
  linear_combination (4 ^ k)^2 * congrArg (· ^ 2) he

private lemma pair_lt {a b : ℕ} (hab : a < b) (hi : i ∈ Ioc 0 k) :
    pair a k i < pair b k i := by
  have ht := Nat.pow_lt_pow_left
    (show center a k < center b k by unfold center; omega) (by decide : 2 ≠ 0)
  rw [← pair_eq _ hi,← pair_eq _ hi] at ht
  omega

private lemma shrink {A B C D F : ℕ} (h₁ : B < D) (h₂ : D < C)
    (he : (C + F) * (B + F) ≤ (A + F) * (D + F)) :
    C*B ≤ A*D ∧ (0 < F → C*B < A*D) := by
  by_cases hf : F = 0
  · simp only [hf,add_zero] at he
    exact ⟨he,by omega⟩
  suffices C*B < A*D from ⟨this.le,fun _ ↦ this⟩
  by_contra! h
  have hh : A+D < B+C := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    nlinarith only [h,h₁,h₂]
  have := Nat.mul_lt_mul_of_pos_left hh (Nat.pos_of_ne_zero hf)
  nlinarith only [he,this,h]

/-- 在固定乘积比上，中心分数随左起点严格增加。 -/
theorem strict (hk : 2 ≤ k) (_hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m k * center n' k < center m' k * center n k := by
  by_contra! h
  have hcomp (i : ℕ) (hi : i ∈ Ioc 0 k) :
      pair m' k i * pair n k i ≤ pair m k i * pair n' k i ∧
      (0 < offset k i → pair m' k i * pair n k i < pair m k i * pair n' k i) := by
    apply shrink (pair_lt hn hi) (pair_lt (by omega : n' < m') hi)
    rw [pair_eq _ hi,pair_eq _ hi,pair_eq _ hi,pair_eq _ hi,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left h _
  have h1 : 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  have hpos : 0 < offset k 1 := Nat.pow_pos (by unfold Nat.dist; omega)
  exact (paired_eq he).not_gt (prod_lt_prod₀
    (fun _ hi ↦ Nat.mul_pos (pair_pos m' hi) (pair_pos n hi))
    (fun i hi ↦ (hcomp i hi).1) ⟨1,h1,(hcomp 1 h1).2 hpos⟩)

private lemma cross_upper {L U : ℕ} (hk : 0 < k) (hm' : n' + k ≤ m')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k)
    (h : ∀ i ∈ Ioc 0 k, pair m k i * L ≤ U * pair n k i) :
    center m' k ^ 2 * L ≤ U * center n' k ^ 2 := by
  by_contra! hlt
  apply (paired_eq he).not_lt
  refine prod_lt_prod_of_nonempty₀
    (fun _ hi ↦ Nat.mul_pos (pair_pos m hi) (pair_pos n' hi)) ?_ ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
  intro i hi
  have hl : center m' k ^ 2 * pair n' k i ≤ pair m' k i * center n' k ^ 2 := by
    rw [← pair_eq _ hi,← pair_eq _ hi]
    nlinarith only [Nat.mul_le_mul_left (offset k i) (pair_lt (by omega : n' < m') hi).le]
  have hu : pair m k i * center n' k ^ 2 < center m' k ^ 2 * pair n k i := by
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    calc
      _ = pair m k i * L * center n' k ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (h i hi)
      _ = U * center n' k ^ 2 * pair n k i := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hlt (pair_pos n hi)
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a := center n' k ^ 2)
  calc
    _ = pair m k i * center n' k ^ 2 * pair n' k i := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hu (pair_pos n' hi)
    _ = center m' k ^ 2 * pair n' k i * pair n k i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

theorem square_bound (hk : 0 < k) (hm' : n' + k ≤ m')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m' k ^ 2 * (center n k ^ 2 - (k - 1)^2) ≤ center m k ^ 2 * center n' k ^ 2 := by
  apply cross_upper hk hm' he
  intro i hi
  have h₁ := pair_eq m hi
  have h₂ := pair_eq n hi
  have h₃ := offset_le hi
  exact Nat.mul_le_mul (by omega) (by omega)

/-- 取最外侧的偏移作为旧分数的上界，同时保留分子中的减项。 -/
theorem sharp_square (hk : 0 < k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m' k ^ 2 * (center n k ^ 2 - (k - 1)^2) ≤
      (center m k ^ 2 - (k - 1)^2) * center n' k ^ 2 := by
  have ht := Nat.pow_lt_pow_left
    (show k-1 < center n k by unfold center; omega) (by decide : 2 ≠ 0)
  have hmn := Nat.pow_le_pow_left
    (show center n k ≤ center m k by unfold center; omega) 2
  apply cross_upper hk hm' he
  intro i hi
  have h₁ := pair_eq m hi
  have h₂ := pair_eq n hi
  have h₃ := offset_le hi
  let r := (k-1)^2 - offset k i
  have hu : pair m k i = center m k ^ 2 - (k-1)^2 + r := by unfold r; omega
  have hv : pair n k i = center n k ^ 2 - (k-1)^2 + r := by unfold r; omega
  rw [hu,hv,add_mul,mul_add]
  exact Nat.add_le_add_left (by rw [mul_comm r]; exact Nat.mul_le_mul_right _ (by omega)) _

private lemma shift {A B T : ℕ} (ht : T ≤ B) (hb : B ≤ A) :
    (A-T)*B = A*(B-T)+(A-B)*T := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show T+b+a-T = b+a by omega,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

private lemma difference {a b : ℕ} (h : b ≤ a) :
    a^2 = (a-b)*(a+b)+b^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

/-- 距离界保留两个中心平方的差。 -/
theorem sharp_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m k * center n' k < center m' k * center n k ∧
    (center m' k * center n k - center m k * center n' k) *
      (center m' k * center n k + center m k * center n' k) *
      (center n k ^ 2 - (k - 1)^2) ≤
      center n' k ^ 2 * (center m k ^ 2 - center n k ^ 2) * (k - 1)^2 := by
  have hs := strict hk hm hm' hn he
  refine ⟨hs,?_⟩
  have ht := Nat.pow_le_pow_left
    (show k-1 ≤ center n k by unfold center; omega) 2
  have hmn := Nat.pow_le_pow_left
    (show center n k ≤ center m k by unfold center; omega) 2
  have hb := sharp_square (by omega) hm hm' he
  have hu := Nat.mul_le_mul_right (center n k ^ 2) hb
  have hv := shift ht hmn
  have hd := difference hs.le
  nlinarith only [hu,congrArg (· * center n' k ^ 2) hv,
    congrArg (· * (center n k ^ 2 - (k - 1)^2)) hd]

/-- 约去中心乘积后仍可保留因子 2 和严格不等号。 -/
theorem strong_gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m k * center n' k < center m' k * center n k ∧
    2 * (center m' k * center n k - center m k * center n' k) *
      (center n k ^ 2 - (k - 1)^2) < center m k * center n' k * (k - 1)^2 := by
  obtain ⟨hs,hb⟩ := sharp_gap hk hm hm' hn he
  refine ⟨hs,?_⟩
  let x := center m' k * center n k
  let y := center m k * center n' k
  let r := center n k ^ 2 - (k-1)^2
  have hr : 0 < r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left
    (show k-1 < center n k by unfold center; omega) (by decide : 2 ≠ 0))
  have hd : 0 < x-y := Nat.sub_pos_of_lt hs
  have he' : 2*y < x+y := by unfold x y; omega
  apply Nat.lt_of_mul_lt_mul_right (a := y)
  calc
    _ = (x-y)*(2*y)*r := by change 2*(x-y)*r*y = _; ring
    _ < (x-y)*(x+y)*r := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left he' hd) hr
    _ ≤ _ := hb
    _ ≤ center n' k ^ 2 * center m k ^ 2 * (k-1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by unfold y; ring

theorem gap (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m') (hn : n < n')
    (he : prodI m k * prodI n' k = prodI m' k * prodI n k) :
    center m k * center n' k < center m' k * center n k ∧
    (center m' k * center n k - center m k * center n' k) *
      (center n k ^ 2 - (k - 1)^2) ≤ center m k * center n' k * (k - 1)^2 := by
  obtain ⟨hs,hb⟩ := strong_gap hk hm hm' hn he
  rw [mul_assoc 2] at hb
  exact ⟨hs,by omega⟩

/-- 各项比的几何平均不小于中心分数。两段可以重叠。 -/
theorem center_power (k : ℕ) (hm : n ≤ m) :
    center m k ^ k * prodI n k ≤ center n k ^ k * prodI m k := by
  rcases hm.eq_or_lt with he|hlt
  · simp [he]
  have hp : (∏ i ∈ Ioc 0 k, center m k ^ 2 * pair n k i) ≤
      ∏ i ∈ Ioc 0 k, center n k ^ 2 * pair m k i := by
    apply prod_le_prod
    intro i hi
    rw [← pair_eq _ hi,← pair_eq _ hi]
    nlinarith only [Nat.mul_le_mul_left (offset k i) (pair_lt hlt hi).le]
  simp only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,pair_prod] at hp
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ k)
  calc
    _ = (center m k ^ 2) ^ k * (4 ^ k * prodI n k ^ 2) := by ring
    _ ≤ _ := hp
    _ = _ := by ring

theorem center_power_dvd (hk : 0 < k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    center m k ^ k ≤ center n k ^ k * Nat.lcmUpto k := by
  obtain ⟨a,b,ha,_,hb,he⟩ := Packets.small_ratio hk hm le_rfl hd
  have hp : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ _ := center_power k (by omega : n ≤ m)
    _ ≤ center n k ^ k * (prodI m k * a) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ha)
    _ = center n k ^ k * b * prodI n k := by rw [he]; ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcmUpto_pos k) hb))

theorem center_le_four (hk : 0 < k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    center m k ≤ 4 * center n k := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  rw [mul_pow,mul_comm (4 ^ k)]
  exact (center_power_dvd hk hm hd).trans (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow k))

end Erdos677.RatioGap
