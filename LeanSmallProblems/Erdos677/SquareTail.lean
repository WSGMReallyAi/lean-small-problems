module

public import LeanSmallProblems.Erdos677.SquareNorm

/-!
# 末两对及其并集的乘积比

只需整段乘积满足由损耗给出的上界，无需不交、前缀覆盖或同值。
-/

@[expose] public section
namespace Erdos677.SquareTail
open PascalClose Period
open scoped Nat

variable {a b k r t : ℕ}

def bound (a b k : ℕ) := k * prodI b k ≤ 4 ^ k * prodI a k

theorem of_order (hk : 0 < k) (hc : lcmInterval b k ≤ lcmInterval a k) :
    bound a b k := by
  have he := recover 0 k
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one] at he
  have hf : k * loss b k ≤ 4 ^ k * loss a k := calc
    _ ≤ k * (k-1)! := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _)
      (Alignment.loss_dvd hk b))
    _ = k ! := Nat.mul_factorial_pred hk.ne'
    _ = Nat.lcmUpto k * loss 0 k := by rw [mul_comm,he]
    _ ≤ _ := Nat.mul_le_mul (lcmUpto_le_four_pow _)
      (Nat.le_of_dvd (loss_pos _ _) (Alignment.minimal_loss _ _))
  unfold bound
  rw [← recover b,← recover a,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul hf hc

theorem scale (h : b + 1 ≤ 4 * (a + 1)) (t : ℕ) :
    prodI b t ≤ 4 ^ t * prodI a t := by
  induction t with
  | zero => simp [prodI]
  | succ i ih =>
    rw [prodI,prodI,pow_succ]
    exact (Nat.mul_le_mul (show b + i + 1 ≤ 4 * (a + i + 1) by omega) ih).trans_eq (by ring)

theorem initial (h : 4 * (a + r) ≤ b + r) : 4 ^ r * prodI a r ≤ prodI b r := by
  induction r with
  | zero => simp [prodI]
  | succ i ih =>
    rw [prodI,prodI,pow_succ]
    exact le_trans (le_of_eq (by ring))
      (Nat.mul_le_mul (show 4 * (a + i + 1) ≤ b + i + 1 by omega) (ih (by omega)))

theorem suffix (h : bound a b (r + t)) (hp : 4 * (a + r) ≤ b + r) :
    (r + t) * prodI (b + r) t ≤ 4 ^ t * prodI (a + r) t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by positivity : 0 < 4 ^ r) (prod_pos a r))
  unfold bound at h
  rw [expand,expand,pow_add] at h
  calc
    _ = (r + t) * (4 ^ r * prodI a r * prodI (b + r) t) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (initial hp))).trans h
      |>.trans_eq (by ring)

theorem double (a : ℕ) : prodI a 2 = (a + 1) * (a + 1 + 1) := by
  simp only [prodI]
  ring

theorem pair_jump (hab : a < b) (he : IsSquare (prodI a 2 * prodI b 2)) :
    29 * prodI a 2 < prodI b 2 ∧ 4 * (a + 2) < b + 2 := by
  rw [double,double] at he ⊢
  have h := SquareNorm.pair (by omega : 0 < a + 1) (by omega : a + 1 < b + 1) he
  refine ⟨h,?_⟩
  by_contra! hl
  have hu := Nat.mul_le_mul (show b + 1 ≤ 7 * (a + 1) by omega)
    (show b + 1 + 1 ≤ 4 * (a + 1 + 1) by omega)
  nlinarith

theorem last (hab : a < b) (hc : bound a b (r + 2)) :
    ¬ IsSquare (prodI (a + r) 2 * prodI (b + r) 2) := by
  intro he
  obtain ⟨h,hp⟩ := pair_jump (by omega : a + r < b + r) he
  have ht := suffix hc (by omega)
  have hl := (Nat.le_mul_of_pos_left _ (by omega : 0 < r + 2)).trans ht
  omega

theorem previous (hab : a < b) (hc : bound a b (r + 4)) :
    ¬ IsSquare (prodI (a + r) 2 * prodI (b + r) 2) := by
  intro he
  obtain ⟨h,hp⟩ := pair_jump (by omega : a + r < b + r) he
  have ht := suffix hc (by omega)
  have hl := (Nat.mul_le_mul_right _ (show 4 ≤ r + 4 by omega)).trans ht
  have h₁ : 4 * prodI (a + r + 2) 2 ≤ prodI (b + r + 2) 2 := by
    rw [double,double]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul
      (show 2 * (a + r + 2 + 1) ≤ b + r + 2 + 1 by omega)
      (show 2 * (a + r + 2 + 1 + 1) ≤ b + r + 2 + 1 + 1 by omega))
  have h₂ := Nat.mul_lt_mul_of_lt_of_le h h₁ (prod_pos _ _)
  have h₃ : 116 * prodI (a + r) 4 < prodI (b + r) 4 := by
    rw [show 4 = 2 + 2 by rfl,expand,expand]
    exact lt_of_eq_of_lt (by ring) h₂
  omega

theorem four (hab : a < b) (hc : bound a b (r + 4)) :
    ¬ IsSquare (prodI (a + r) 4 * prodI (b + r) 4) := by
  intro he
  rw [← SquareNorm.four_eq,← SquareNorm.four_eq] at he
  have h := SquareNorm.large (by omega : 0 < a + r + 1) (by omega : a + r + 1 < b + r + 1) he
  rw [SquareNorm.four_eq,SquareNorm.four_eq] at h
  have hp : 4 * (a + r + 1) < b + r + 1 := by
    by_contra! hl
    have := scale hl 4
    omega
  have ht := suffix hc (by omega)
  have hl := (Nat.le_mul_of_pos_left _ (by omega : 0 < r + 4)).trans ht
  omega

end Erdos677.SquareTail
