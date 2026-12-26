module

public import LeanSmallProblems.Erdos677.RayBound
public import LeanSmallProblems.Erdos677.BandUnique

/-!
# 由分母恢复唯一分子

用严格下界与上端的幂比较代替开实数根。算法只读分母、长度和周期系数，
中心的共同因子仅用于证明上端比较成立。
-/

@[expose] public section
namespace Erdos677.Ray

variable {p q g k A B : ℕ}

def numerator (q k A B : ℕ) : ℕ :=
  bisect (fun p ↦ B ^ 2 * (q ^ 2) ^ k ≤ A ^ 2 * (p ^ 2) ^ k) 0 (4 * q + 1) - 1

theorem numerator_of_bracket (hp : p ≤ 4 * q)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k)
    (hs : B ^ 2 * (q ^ 2) ^ k ≤ A ^ 2 * ((p + 1) ^ 2) ^ k) :
    numerator q k A B = p := by
  let P := fun z : ℕ ↦ B ^ 2 * (q ^ 2) ^ k ≤ A ^ 2 * (z ^ 2) ^ k
  have hm : ∀ x y, x ≤ y → P x → P y := fun _ _ h h' ↦
    h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) k))
  have h₀ : ¬ P 0 := fun h ↦ hd.not_ge (hm _ p (Nat.zero_le _) h)
  have hh : P (4 * q + 1) := hm _ _ (Nat.succ_le_succ hp) hs
  obtain ⟨h₁,h₂⟩ := bisect_spec P hm 0 (4 * q + 1) h₀ hh
  have h₃ : ¬ bisect P 0 (4 * q + 1) ≤ p := fun h ↦ hd.not_ge (hm _ _ h h₁)
  have h₄ := h₂ (p + 1) hs
  change bisect P 0 (4 * q + 1) - 1 = p
  omega

theorem numerator_upper (hq : 0 < q) (hg : 0 < g) (hp : p ≤ 4 * q)
    (ht : (2 * q + 1) * (k - 1) ^ 2 ≤ (q * g) ^ 2)
    (hu : B ^ 2 * ((q * g) ^ 2 - (k - 1) ^ 2) ^ k ≤ A ^ 2 * ((p * g) ^ 2) ^ k) :
    B ^ 2 * (q ^ 2) ^ k ≤ A ^ 2 * ((p + 1) ^ 2) ^ k := by
  have h₁ : (p + 1)^2 ≤ (2*p + 1) * (2*q+1) := by
    linarith only [Nat.mul_le_mul_right p hp,Nat.zero_le q]
  have h₂ : (p + 1)^2 * (k - 1)^2 ≤ (2*p + 1) * (q * g)^2 := by
    apply (Nat.mul_le_mul_right _ h₁).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ht
  have h₃ : (p * g)^2 * q^2 ≤ (p + 1)^2 * ((q * g)^2 - (k - 1)^2) := by
    rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    linarith only [h₂]
  have h₄ : 0 < (q * g)^2 - (k - 1)^2 := by
    have hx := Nat.mul_le_mul_right ((k-1)^2) (show 2 ≤ 2*q+1 by omega)
    have hy := Nat.pow_pos (Nat.mul_pos hq hg) (n := 2)
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((q * g)^2 - (k - 1)^2)^k from Nat.pow_pos h₄)
  rw [mul_right_comm (B ^ 2)]
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [mul_assoc,mul_assoc (A ^ 2),← mul_pow _ _ k,← mul_pow _ _ k]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ k)

theorem numerator_sharp (hq : 0 < q) (hg : 0 < g) (hp : p ≤ 4 * q)
    (ht : (2 * q + 1) * (k - 1) ^ 2 ≤ (q * g) ^ 2)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k)
    (hu : B ^ 2 * ((q * g) ^ 2 - (k - 1) ^ 2) ^ k ≤ A ^ 2 * ((p * g) ^ 2) ^ k) :
    numerator q k A B = p :=
  numerator_of_bracket hp hd (numerator_upper hq hg hp ht hu)

theorem numerator_bracket (hq : 0 < q) (hg : 0 < g) (hp : p ≤ 4 * q)
    (ht : 3 * (k - 1) ^ 2 ≤ q * g ^ 2)
    (hu : B ^ 2 * ((q * g) ^ 2 - (k - 1) ^ 2) ^ k ≤ A ^ 2 * ((p * g) ^ 2) ^ k) :
    B ^ 2 * (q ^ 2) ^ k ≤ A ^ 2 * ((p + 1) ^ 2) ^ k := by
  apply numerator_upper hq hg hp _ hu
  calc
    _ ≤ 3 * q * (k-1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = q * (3 * (k-1)^2) := by ring
    _ ≤ q * (q * g^2) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

theorem numerator_eq (hq : 0 < q) (hg : 0 < g)
    (hp : p ≤ 4 * q) (ht : 3 * (k - 1) ^ 2 ≤ q * g ^ 2)
    (hd : A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k)
    (hu : B ^ 2 * ((q * g) ^ 2 - (k - 1) ^ 2) ^ k ≤ A ^ 2 * ((p * g) ^ 2) ^ k) :
    numerator q k A B = p :=
  numerator_of_bracket hp hd (numerator_bracket hq hg hp ht hu)

end Erdos677.Ray
