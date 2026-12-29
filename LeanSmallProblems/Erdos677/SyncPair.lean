module

public import Mathlib

/-!
# 两个反向偏差的乘积比较

如果小位置向下、大位置向上，而总乘积比不增加，则两个相对偏差的
乘积有一个与点数无关的上界。全程用自然数，不作近似。
-/

@[expose] public section
namespace Erdos677.SyncPair

def mass (x d : ℕ) := x * (x + d)

variable {A U V B a b d : ℕ}

lemma positive (hx : 0 < A) (d : ℕ) : 0 < mass A d :=
  Nat.mul_pos hx (Nat.add_pos_left hx d)

lemma square (b P : ℕ) (h : b * b ≤ P) : 4 * (b * b) * (P - b * b) ≤ P * P := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
  rw [hz,Nat.add_sub_cancel_left]
  rcases le_total (b * b) z with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le (t * t)]
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    nlinarith only [Nat.zero_le (t * t)]

lemma ratios (hd : 0 < d) (ha : U = A + a) (hb : B = V + b)
    (h : (A + d) * (B + d) * (U * V) ≤ (U + d) * (V + d) * (A * B)) :
    a * V * (B + d) ≤ b * A * (U + d) ∧
    a * B * (V + d) ≤ b * U * (A + d) := by
  subst U B
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hd <;> nlinarith only [h]

lemma compare (hu : U ≤ V) (ha : U = A + a) (hb : B = V + b)
    (h₁ : a * V * (B + d) ≤ b * A * (U + d))
    (h₂ : a * B * (V + d) ≤ b * U * (A + d)) :
    a * mass V d * mass B d ≤ b * mass A d * (mass B d - b * b) := by
  have he : B * (V + d) + b * V = mass B d - b * b := by
    apply Nat.eq_sub_of_add_eq
    rw [hb,mass]
    ring
  have h₃ : (U + d) * (B * (V + d)) ≤ (A + d) * (mass B d - b * b) := by
    rw [← he,ha]
    calc
      _ = (A + d) * (B * (V + d)) + a * B * (V + d) := by ring
      _ ≤ (A + d) * (B * (V + d)) + b * V * (A + d) := by
        apply Nat.add_le_add_left
        exact h₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
      _ = _ := by ring
  calc
    _ = (a * V * (B + d)) * (B * (V + d)) := by unfold mass; ring
    _ ≤ (b * A * (U + d)) * (B * (V + d)) := Nat.mul_le_mul_right _ h₁
    _ = b * A * ((U + d) * (B * (V + d))) := by ring
    _ ≤ b * A * ((A + d) * (mass B d - b * b)) := Nat.mul_le_mul_left _ h₃
    _ = _ := by unfold mass; ring

theorem bound (hd : 0 < d) (hu : U ≤ V) (ha : U = A + a) (hb : B = V + b)
    (h : (A + d) * (B + d) * (U * V) ≤ (U + d) * (V + d) * (A * B))
    (hv : 0 < B) : 4 * mass V d * (a * b) ≤ mass A d * mass B d := by
  obtain ⟨h₁,h₂⟩ := ratios hd ha hb h
  apply Nat.le_of_mul_le_mul_right _ (positive hv d)
  have hs := square b (mass B d) (Nat.mul_le_mul (by omega) (by omega))
  calc
    _ = 4 * b * (a * mass V d * mass B d) := by ring
    _ ≤ 4 * b * (b * mass A d * (mass B d - b * b)) :=
      Nat.mul_le_mul_left _ (compare hu ha hb h₁ h₂)
    _ = mass A d * (4 * (b * b) * (mass B d - b * b)) := by ring
    _ ≤ mass A d * (mass B d * mass B d) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem strict (hd : 0 < d) (hu : U ≤ V) (ha : A < U) (hb : V < B)
    (hl : d * d < 4 * mass V d)
    (hc : mass A d * mass B d ≤ d * d * ((U - A) * (B - V))) :
    (U + d) * (V + d) * (A * B) < (A + d) * (B + d) * (U * V) := by
  by_contra! h
  have hh := bound hd hu (Nat.add_sub_of_le ha.le).symm (Nat.add_sub_of_le hb.le).symm h
    (by omega)
  exact (Nat.mul_lt_mul_of_pos_right hl
    (Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb))).not_ge (hh.trans hc)

end Erdos677.SyncPair
