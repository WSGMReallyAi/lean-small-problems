module

public import Mathlib

/-!
# 固定中心射线后二次比值的首个严格越界点

在分母为正的区间里，两个一次式的比值单调。用整数幂差估计给出显式右端，
二分时左端始终不满足条件，右端始终满足条件。
-/

@[expose] public section
namespace Erdos677.Ray

variable {p q k A B s t : ℕ}

def crosses (p q k A B t : ℕ) : Prop :=
  k ^ 2 - 1 < 3 * q ^ 2 * t ∧
    A ^ 2 * (3 * p ^ 2 * t - (k ^ 2 - 1)) ^ k <
      B ^ 2 * (3 * q ^ 2 * t - (k ^ 2 - 1)) ^ k

instance (p q k A B t : ℕ) : Decidable (crosses p q k A B t) := by
  unfold crosses
  infer_instance

private lemma ratio_mono {P Q C : ℕ} (hp : Q ≤ P) (hle : s ≤ t) (hs : C < Q * s) :
    (P*t-C)*(Q*s-C) ≤ (P*s-C)*(Q*t-C) := by
  have h₁ := hs.le.trans (Nat.mul_le_mul_right s hp)
  have h₂ := hs.le.trans (Nat.mul_le_mul_left Q hle)
  have h₃ := h₁.trans (Nat.mul_le_mul_left P hle)
  zify [h₁,h₂,h₃,hs.le]
  have h₄ := Nat.mul_le_mul_left C (show P * s + Q * t ≤ P * t + Q * s by
    nlinarith only [Nat.mul_le_mul_left (t-s) hp, show t-s+s=t by omega,
      congrArg (P * ·) (show t-s+s=t by omega),congrArg (Q * ·) (show t-s+s=t by omega)])
  zify at h₄
  linarith only [h₄]

theorem crosses_mono (hp : q ≤ p) (hle : s ≤ t) (hs : crosses p q k A B s) :
    crosses p q k A B t := by
  obtain ⟨h₁,h₂⟩ := hs
  have ht := h₁.trans_le (Nat.mul_le_mul_left _ hle)
  have hr := ratio_mono (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hp 2)) hle h₁
  refine ⟨ht,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := (3 * q ^ 2 * s - (k ^ 2 - 1)) ^ k)
  have h := Nat.pow_le_pow_left hr k
  rw [mul_pow,mul_pow (3 * p ^ 2 * s - _) (3 * q ^ 2 * t - _)] at h
  have h' := Nat.mul_lt_mul_of_pos_right h₂
    (show 0 < (3 * q ^ 2 * t - (k ^ 2 - 1)) ^ k from Nat.pow_pos (Nat.sub_pos_of_lt ht))
  linarith only [Nat.mul_le_mul_left (A ^ 2) h,h']

private lemma pow_loss {X C : ℕ} (hc : C ≤ X) (k : ℕ) :
    X ^ k * X ≤ (X-C) ^ k * X + k * C * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ (X-C)]
    have h₁ := Nat.mul_le_mul_right X ih
    have h₂ := Nat.mul_le_mul_right (C * X) (Nat.pow_le_pow_left (Nat.sub_le X C) k)
    have h₃ := congrArg (fun z ↦ (X-C)^k * z * X) (Nat.sub_add_cancel hc)
    linarith only [h₁,h₂,h₃]

private lemma strict_pow {X C a b : ℕ} (hd : a < b) (hc : C ≤ X) (hx : k * C * b < X) :
    a * X ^ k < b * (X-C) ^ k := by
  apply Nat.lt_of_mul_lt_mul_right (a := X)
  have h₁ := Nat.mul_le_mul_left b (pow_loss hc k)
  have h₂ := Nat.mul_le_mul_right (X ^ k * X) (show a+1 ≤ b from hd)
  have h₃ := Nat.mul_lt_mul_of_pos_right hx (show 0 < X ^ k from Nat.pow_pos (by omega))
  linarith only [h₁,h₂,h₃]

def upper (q k B : ℕ) := 1 + k * (k ^ 2 - 1) * B ^ 2 * (q ^ 2) ^ k

theorem crosses_upper (hk : 3 ≤ k) (hq : 0 < q)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k) :
    crosses p q k A B (upper q k B) := by
  let X := 3 * upper q k B
  let C := k ^ 2 - 1
  have hx : k * C * (B ^ 2 * (q ^ 2) ^ k) < X := by
    unfold X C upper
    rw [← mul_assoc]
    omega
  have hc : C < X := by
    have hb : 0 < B ^ 2 * (q ^ 2) ^ k := by omega
    exact (show C ≤ k * C * (B ^ 2 * (q ^ 2) ^ k) by
      exact (Nat.le_mul_of_pos_left C (by omega : 0 < k)).trans
        (Nat.le_mul_of_pos_right _ hb)).trans_lt hx
  have hq' : 0 < q ^ 2 := Nat.pow_pos hq
  have hy : X ≤ q ^ 2 * X := Nat.le_mul_of_pos_left X hq'
  have hz : q ^ 2 * (X-C) ≤ q ^ 2 * X - C := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ hq') _
  unfold crosses
  rw [show 3 * q ^ 2 * upper q k B = q ^ 2 * X by unfold X; ring,
      show 3 * p ^ 2 * upper q k B = p ^ 2 * X by unfold X; ring]
  refine ⟨hc.trans_le hy,?_⟩
  calc
    _ ≤ A ^ 2 * (p ^ 2 * X) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = A ^ 2 * (p ^ 2) ^ k * X ^ k := by rw [mul_pow (p^2),mul_assoc]
    _ < B ^ 2 * (q ^ 2) ^ k * (X-C) ^ k := strict_pow hd hc.le hx
    _ = B ^ 2 * (q ^ 2 * (X-C)) ^ k := by rw [mul_pow (q^2),mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)

section Search

variable (P : ℕ → Prop) [DecidablePred P]

def bisect (lo hi : ℕ) : ℕ :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if P mid then bisect lo mid else bisect mid hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

theorem bisect_spec (hm : ∀ i j, i ≤ j → P i → P j) (lo hi : ℕ) (hl : ¬ P lo) (hh : P hi) :
    P (bisect P lo hi) ∧ ∀ i, P i → bisect P lo hi ≤ i := by
  rw [bisect]
  split
  · dsimp only
    split
    · rename_i hm'
      exact bisect_spec hm lo _ hl hm'
    · rename_i hm'
      exact bisect_spec hm _ hi hm' hh
  · refine ⟨hh,?_⟩
    intro i h
    have : ¬ i ≤ lo := fun hle ↦ hl (hm i lo hle h)
    omega
termination_by hi - lo
decreasing_by all_goals omega

end Search

def first (p q k A B : ℕ) : ℕ := bisect (crosses p q k A B) 0 (upper q k B)

theorem first_spec (hk : 3 ≤ k) (hq : 0 < q) (hp : q ≤ p)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k) :
    crosses p q k A B (first p q k A B) ∧ ∀ s, crosses p q k A B s → first p q k A B ≤ s :=
  bisect_spec _ (fun _ _ ↦ crosses_mono hp) _ _ (by simp [crosses]) (crosses_upper hk hq hd)

theorem first_le_iff (hk : 3 ≤ k) (hq : 0 < q) (hp : q ≤ p)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k) :
    first p q k A B ≤ t ↔ crosses p q k A B t :=
  let hf := first_spec hk hq hp hd
  ⟨fun h ↦ crosses_mono hp h hf.1, hf.2 t⟩

end Erdos677.Ray
