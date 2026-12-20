module

public import LeanSmallProblems.Erdos677.Recurrence

/-!
# Erdős 677 的联合对角线整除

在第 j 步，偏移绝对值不超过 j 的每个约化商均整除同一正整数。
-/

@[expose] public section
namespace Erdos677.Recurrence
open Finset Diagonal

def center (m n k : ℕ) : ℤ := (m : ℤ) + n + k + 1

def E (m n k A B : ℕ) (j : ℕ) : ℤ :=
  err (k : ℤ) ((m : ℤ) - n) (center m n k) A B j

private theorem center_gt (m n k : ℕ) : (k : ℤ) < center m n k := by
  unfold center
  omega

theorem last_zero {m n k A B : ℕ} (h : prodI m k * A = prodI n k * B) :
    E m n k A B k = 0 := by
  have hh := terminal k _ (center_gt m n k) ((m : ℤ) - n)
  rw [at_start k n _ _ (by unfold center; ring),
    at_start k m _ _ (by unfold center; ring),err] at hh
  have he : (prodI m k : ℤ) * A = (prodI n k : ℤ) * B := by exact_mod_cast h
  have hp : 0 < (prodI n k : ℤ) := by
    rw [← prod_Ioc_eq_prodI]
    exact_mod_cast prod_Ioc_pos n k
  unfold E err
  apply mul_left_cancel₀ (show (2 : ℤ) ^ k * prodI n k ≠ 0 by positivity)
  linear_combination (A : ℤ) * hh - 2^k * f (k : ℤ) ((m : ℤ) - n) (center m n k) k * he

theorem f_mod {d d' q : ℤ} (h : d ≡ d' [ZMOD q]) (k x : ℤ) (j : ℕ) :
    f k d x j ≡ f k d' x j [ZMOD q] := by
  induction j using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one => exact (h.mul_left k).sub (Int.ModEq.refl x)
  | more j h₁ h₂ =>
    simp only [f]
    exact ((((h.pow 2).sub (Int.ModEq.refl _)).mul_left _).mul h₁).sub (h₂.mul_left _)

theorem block_mod (t a : ℕ) {x d q : ℤ}
    (h : x + d ≡ 2 * a + t + 1 [ZMOD q]) :
    block t x d ≡ 2 ^ t * (prodI a t : ℤ) [ZMOD q] := by
  rw [← at_start t a (2*a+t+1) 0 (by ring)]
  apply Int.ModEq.prod
  intro i _
  rw [add_zero]
  exact ((h.sub (Int.ModEq.refl _)).add (Int.ModEq.refl _)).add (Int.ModEq.refl _)

theorem propagate {q k d x A B : ℤ} {t j : ℕ}
    (h : q ∣ err k d x A B t) (hd : q ∣ d ^ 2 - (t : ℤ) ^ 2)
    (hz : t = 0 → q ∣ d) (ht : t ≤ j) : q ∣ err k d x A B j := by
  have hn : q ∣ err k d x A B (t+1) := by
    cases t with
    | zero =>
      have hh : err k d x A B 1 = k*d*(B+A) - x * err k d x A B 0 := by
        simp [err,f]; ring
      rw [hh]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hz rfl) _) _)
        (dvd_mul_of_dvd_right h _)
    | succ t =>
      rw [step]
      push_cast at hd
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
        (dvd_mul_of_dvd_right h _)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction u using Nat.twoStepInduction with
  | zero => exact h
  | one => exact hn
  | more u h₁ h₂ =>
    rw [← add_assoc,step,add_assoc t u 1]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)

private theorem combine {q x d v w u A B : ℤ} {a b t : ℕ}
    (hv : v ≡ u * block t x d [ZMOD q])
    (hw : w ≡ u * block t x (-d) [ZMOD q])
    (ha : x + d ≡ 2 * a + t + 1 [ZMOD q])
    (hb : x + -d ≡ 2 * b + t + 1 [ZMOD q])
    (he : A * prodI b t ≡ B * prodI a t [ZMOD q]) : q ∣ B * v - A * w := by
  apply Int.modEq_iff_dvd.mp
  have hv' := hv.trans ((block_mod t a ha).mul_left u)
  have hw' := hw.trans ((block_mod t b hb).mul_left u)
  apply (hw'.mul_left A).trans
  apply Int.ModEq.trans _ (hv'.mul_left B).symm
  convert he.mul_left (u * 2 ^ t) using 1 <;> ring

/-- 距离为 d+t 的对角线上，所有后续步都吸收同一个商。 -/
theorem plus_dvd {m n k d A B t j : ℕ} (hm : m = n + d)
    (he : prodI m k * A = prodI n k * B) (ht : t ≤ k) (hj : t ≤ j) :
    (residual (d+t) n (k-t) : ℤ) ∣ E m n k A B j := by
  let q : ℤ := residual (d+t) n (k-t)
  let x := center m n k
  have hq : q ∣ (d : ℤ) + t := by unfold q; exact_mod_cast residual_dvd (d+t) n (k-t)
  have hm' : (m : ℤ) - n = d := by omega
  have hd : (d : ℤ) ≡ -(t : ℤ) [ZMOD q] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact hq))
  obtain ⟨u,hu⟩ := proportional t x (by unfold x center; omega)
  have h₁ := f_mod hd (k : ℤ) x t
  have h₂ := f_mod hd.neg (k : ℤ) x t
  rw [swap_neg (k : ℤ) t,hu] at h₁
  rw [neg_neg,swap (k : ℤ) t,(show f (t : ℤ) k x t = u * block t x (-(k : ℤ)) by
    simpa only [neg_neg] using hu (-k))] at h₂
  unfold E
  rw [hm']
  apply propagate _ _ _ hj
  · apply combine (A := A) (B := B) (a := n+(k-t)) (b := m) h₁ h₂
    · rw [Int.modEq_iff_dvd]
      convert dvd_neg.mpr hq using 1
      unfold x center
      omega
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center
      omega
    · rw [Int.modEq_iff_dvd]
      unfold q; exact_mod_cast Nat.modEq_iff_dvd.mp (Diagonal.plus hm he ht)
  · rw [sq_sub_sq]
    exact dvd_mul_of_dvd_left hq _
  · intro h
    simpa [q,h] using hq

/-- 距离为 d-t 的对角线上，所有后续步都吸收同一个商。 -/
theorem minus_dvd {m n k d A B t j : ℕ} (hm : m = n + d)
    (he : prodI m k * A = prodI n k * B) (ht : t ≤ k) (ht' : t ≤ d) (hj : t ≤ j) :
    (residual (d-t) (n+t) (k-t) : ℤ) ∣ E m n k A B j := by
  let q : ℤ := residual (d-t) (n+t) (k-t)
  let x := center m n k
  have hq : q ∣ (d : ℤ) - t := by
    rw [← Nat.cast_sub ht']
    unfold q; exact_mod_cast residual_dvd (d-t) (n+t) (k-t)
  have hm' : (m : ℤ) - n = d := by omega
  have hd : (d : ℤ) ≡ t [ZMOD q] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hq)
  obtain ⟨u,hu⟩ := proportional t x (by unfold x center; omega)
  have h₁ := f_mod hd (k : ℤ) x t
  have h₂ := f_mod hd.neg (k : ℤ) x t
  rw [swap (k : ℤ) t,(show f (t : ℤ) k x t = u * block t x (-(k : ℤ)) by
    simpa only [neg_neg] using hu (-k))] at h₁
  rw [swap_neg (k : ℤ) t,hu] at h₂
  unfold E
  rw [hm']
  apply propagate _ _ _ hj
  · apply combine (A := A) (B := B) (a := n) (b := m+(k-t)) h₁ (by simpa only [neg_neg] using h₂)
    · rw [Int.modEq_iff_dvd]
      convert dvd_neg.mpr hq using 1
      unfold x center
      omega
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center
      omega
    · rw [Int.modEq_iff_dvd]
      unfold q; exact_mod_cast Nat.modEq_iff_dvd.mp (Diagonal.minus hm he ht ht')
  · rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hq _
  · intro h
    simpa [q,h] using hq

/-- 把递推写成往前一步与往后一步的正线性关系。 -/
theorem balance (m n k A B j : ℕ) :
    ((k : ℤ)^2 - ((j : ℤ)+1)^2) * (((m : ℤ)-n)^2 - ((j : ℤ)+1)^2) * E m n k A B j =
      (2*(j : ℤ)+3) * center m n k * E m n k A B (j+1) + E m n k A B (j+2) := by
  unfold E
  rw [step]
  ring

/-- 只用初值和终值反推内部符号，允许交换间距与中心。 -/
theorem err_positive {k : ℕ} {d x A B : ℤ} (hd : (k : ℤ) ≤ d) (hx : 0 < x)
    (h₀ : 0 < err (k : ℤ) d x A B 0) (hk : err (k : ℤ) d x A B k = 0)
    {j : ℕ} (hj : j < k) : 0 < err (k : ℤ) d x A B j := by
  have weights (t : ℕ) (ht : t+1 < k) :
      0 < ((k : ℤ)^2 - ((t : ℤ)+1)^2) * (d^2 - ((t : ℤ)+1)^2) ∧
      0 < (2*(t : ℤ)+3) * x := by
    rw [sq_sub_sq,sq_sub_sq]
    exact ⟨mul_pos (mul_pos (by omega) (by omega)) (mul_pos (by omega) (by omega)),
      mul_pos (by omega) hx⟩
  have rel (t : ℕ) :
      ((k : ℤ)^2 - ((t : ℤ)+1)^2) * (d^2 - ((t : ℤ)+1)^2) * err (k : ℤ) d x A B t =
      (2*(t : ℤ)+3) * x * err (k : ℤ) d x A B (t+1) + err (k : ℤ) d x A B (t+2) := by
    rw [step]; ring
  have impossible (t : ℕ) (ht : t < k) (h₁ : err (k : ℤ) d x A B t ≤ 0)
      (h₂ : err (k : ℤ) d x A B (t+1) ≤ 0) : False := by
    induction t with
    | zero =>
      exact h₀.not_ge h₁
    | succ t ih =>
      obtain ⟨ha,hb⟩ := weights t ht
      apply ih (by omega) _ h₁
      apply nonpos_of_mul_nonpos_right _ ha
      rw [rel]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.le h₁) h₂
  have back (t : ℕ) (ht : t < k) (h₁ : 0 < err (k : ℤ) d x A B t)
      (h₂ : 0 ≤ err (k : ℤ) d x A B (t+1)) (hj' : j ≤ t) : 0 < err (k : ℤ) d x A B j := by
    induction t with
    | zero => rwa [show j = 0 by omega]
    | succ t ih =>
      rcases hj'.eq_or_lt with h | h
      · rwa [h]
      obtain ⟨ha,hb⟩ := weights t ht
      apply ih (by omega) _ h₁.le (by omega)
      apply pos_of_mul_pos_right _ ha.le
      rw [rel]
      exact add_pos_of_pos_of_nonneg (mul_pos hb h₁) h₂
  have hz : err (k : ℤ) d x A B (k-1+1) = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hk
  exact back (k-1) (by omega) (lt_of_not_ge (fun h ↦
    impossible (k-1) (by omega) h hz.le)) hz.ge (by omega)

/-- 终点之前的每个余项都严格为正。 -/
theorem positive {m n k A B : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) {j : ℕ} (hj : j < k) :
    0 < E m n k A B j := by
  refine err_positive (d := (m : ℤ)-n) (x := center m n k) (A := A) (B := B)
    (by omega) (by unfold center; omega) ?_ (last_zero he) hj
  simp only [err,f,mul_one]
  omega

theorem ratio_bound {m n k A B j : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) (hj : j + 1 < k) :
    (2*(j : ℤ)+3) * center m n k * E m n k A B (j+1) ≤
    ((k : ℤ)^2 - ((j : ℤ)+1)^2) * (((m : ℤ)-n)^2 - ((j : ℤ)+1)^2) * E m n k A B j := by
  rw [balance]
  apply le_add_of_nonneg_right
  rcases (show j+2 ≤ k by omega).eq_or_lt with h | h
  · rw [h,last_zero he]
  · exact (positive hm hab he h).le

end Erdos677.Recurrence
