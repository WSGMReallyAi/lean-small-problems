module

public import LeanSmallProblems.Erdos677.PascalCells
public import LeanSmallProblems.Erdos677.PascalClose

/-!
# 公共步长与修正量之间的精确判据

两项在同一模数下同余。让两项都在一个开区间里即可强制相等，
前缀本身不必整除另一段。模数由整张公因数表确定。
-/

@[expose] public section
namespace Erdos677.PascalBridge
open PascalCells PascalClose Period Packets

variable {a b r t s z A B U V F D : ℕ}

theorem residue (hu : U * s = F * A) (hv : V * z = F * B) (hs : s ≤ z) :
    z * (U * (s + 1)) + (z + 1) * F * B =
      z * (V * (z + 1)) + U * (z - s) + (z + 1) * F * A := by
  rw [show (z + 1) * F * B = (z + 1) * (V * z) by rw [hv,mul_assoc],
    show (z + 1) * F * A = (z + 1) * (U * s) by rw [hu,mul_assoc],
    Nat.mul_sub]
  apply Nat.add_right_cancel (m := U * s)
  rw [add_right_comm _ ((z + 1) * (U * s)),add_assoc (z * (V * (z + 1))),
    Nat.sub_add_cancel (Nat.mul_le_mul_left U hs)]
  ring

/-- 共同步长 D 可以由任何方式获得。两个严格界使用同一份容量。 -/
theorem certify (hu : 0 < U) (hs : s < z)
    (ha : U * s = F * A) (hb : V * z = F * B) (hd : D ∣ A) (he : D ∣ B)
    (hfull : A = B → D = A) (hs₀ : 0 < s) :
    A = B ↔
      U * (z - s) < (z + 1) * F * D ∧
      z * (V * (z + 1)) < z * (U * (s + 1)) ∧
      z * (U * (s + 1)) < z * (V * (z + 1)) + (z + 1) * F * D := by
  have h := residue ha hb hs.le
  have h₀ := Nat.mul_pos hu (Nat.sub_pos_of_lt hs)
  constructor
  · intro h₁
    have h₂ : U * (z - s) < (z + 1) * F * D := by
      rw [hfull h₁,mul_assoc,← ha]
      calc
        _ < U * (z + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hu
        _ ≤ (z + 1) * (U * s) := by
          rw [mul_comm U (z + 1)]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hs₀)
    rw [h₁] at h
    exact ⟨h₂,by omega,by omega⟩
  · intro h₁
    rcases lt_trichotomy A B with hl|eq|hl
    · have h₂ := Nat.mul_le_mul_left ((z + 1) * F) (spacing hd he hl)
      rw [mul_add] at h₂
      omega
    · exact eq
    · have h₂ := Nat.mul_le_mul_left ((z + 1) * F) (spacing he hd hl)
      rw [mul_add] at h₂
      omega

/-- U,V 是删去同长度尾段后，分别乘上另一段损耗的前缀乘积。 -/
def left (a b r t : ℕ) := loss b (r + t) * prodI a r

def capacity (a b r t : ℕ) :=
  (prodI (b + r) t + 1) * (loss a (r + t) * loss b (r + t)) *
    (grid (r + t)).lcm (cell a b)

theorem whole (hab : a < b) (ht : 0 < t) :
    let s := prodI (a + r) t
    let z := prodI (b + r) t
    let U := left a b r t
    let V := left b a r t
    let K := capacity a b r t
    lcmInterval a (r + t) = lcmInterval b (r + t) ↔
      U * (z - s) < K ∧ z * (V * (z + 1)) < z * (U * (s + 1)) ∧
      z * (U * (s + 1)) < z * (V * (z + 1)) + K := by
  let F := loss a (r + t) * loss b (r + t)
  have ha : left a b r t * prodI (a + r) t = F * lcmInterval a (r + t) := by
    unfold left F
    rw [mul_assoc,← expand,← recover]
    ring
  have hb : left b a r t * prodI (b + r) t = F * lcmInterval b (r + t) := by
    unfold left F
    rw [mul_assoc,← expand,← recover]
    ring
  dsimp only [capacity]
  rw [PascalCells.read]
  exact certify
    (Nat.mul_pos (loss_pos _ _) (PascalClose.prod_pos _ _)) (inc (by omega) ht)
    ha hb (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (fun h => Nat.gcd_eq_left h.dvd)
      (PascalClose.prod_pos _ _)

end Erdos677.PascalBridge
