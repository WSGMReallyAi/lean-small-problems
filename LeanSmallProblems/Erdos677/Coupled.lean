module

public import LeanSmallProblems.Erdos677.Affine

/-!
# Erdős 677 两个方向的联合整除和高度限制

将任意线性组合送入全矩阵。两个首项的整除量还须同时吸收中心因子和邻窗商。
-/

@[expose] public section
namespace Erdos677.Coupled
open Finset Packets Period Recurrence Diagonal Reflect

variable {m n k d X A B : ℕ}

/-- 两侧邻窗与中心的强制因子。 -/
def normal (d X n k : ℕ) :=
  pivot d X n k * (residual (d - 1) (n + 1) (k - 1)).lcm (residual (d + 1) n (k - 1))

def reverse (d X n k : ℕ) :=
  pivot X d n k * (residual (X - 1) n (k - 1)).lcm (residual (X + 1) (n + 1) (k - 1))

def shared (d X n k : ℕ) :=
  if Odd k then pivot d X n k * residual X n k else 1

/-- 对 P d + Q X 读取所有格子的两层整除。 -/
def scan (m n k A B : ℕ) (P Q : ℤ) :=
  AffineLaw.read m n k A B (P + Q) (Q - P) (Q * (k + 1)) (grid k)

def needE (m n k d X A B : ℕ) :=
  ((normal d X n k).lcm (shared d X n k)).lcm
    (scan m n k A B ((k : ℤ) * (B + (A : ℤ))) ((A : ℤ) - B))

def needF (m n k d X A B : ℕ) :=
  let a := (-1 : ℤ) ^ k * A
  ((reverse d X n k).lcm (shared d X n k)).lcm
    (scan m n k A B (a - B) ((k : ℤ) * (B + a)))

theorem scan_dvd (ha : 0 < A) (h : prodI m k * A = prodI n k * B) (P Q : ℤ) :
    scan m n k A B P Q ∣ (P * ((m : ℤ) - n) + Q * center m n k).natAbs := by
  unfold scan
  rw [show P * ((m : ℤ) - n) + Q * center m n k =
    (P + Q) * m + (Q - P) * n + Q * (k + 1) by unfold center; ring]
  exact AffineLaw.forced Subset.rfl ha h _ _ _

/-- 任意多方向共用同一对起点和系数，允许负权。 -/
theorem pencil (ha : 0 < A) (h : prodI m k * A = prodI n k * B) (u v : ℤ) :
    let a := (-1 : ℤ) ^ k * A
    let P := u * k * (B + (A : ℤ)) + v * (a - B)
    let Q := u * ((A : ℤ) - B) + v * k * (B + a)
    scan m n k A B P Q ∣ (u * E m n k A B 1 + v * F m n k A B 1).natAbs := by
  intro a P Q
  rw [show u * E m n k A B 1 + v * F m n k A B 1 =
    P * ((m : ℤ) - n) + Q * center m n k by unfold P Q a; simp only [E,F,err,f]; ring]
  exact scan_dvd ha h _ _

theorem both (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 2 ≤ k) (hd : k < d)
    (ha : 0 < A) (h : prodI m k * A = prodI n k * B) :
    needE m n k d X A B ∣ (E m n k A B 1).natAbs ∧
    needF m n k d X A B ∣ (F m n k A B 1).natAbs := by
  have hp : (pivot d X n k : ℤ) ∣ E m n k A B 1 := by
    rw [E,show center m n k = X by unfold center; omega,show (m : ℤ)-n=d by omega]
    apply first_pivot
    simpa [E,err,f] using Recurrence.plus_dvd hm h (Nat.zero_le k) le_rfl
  have hq : (pivot X d n k : ℤ) ∣ F m n k A B 1 := by
    rw [F,show center m n k = X by unfold center; omega,show (m : ℤ)-n=d by omega]
    apply first_pivot
    simpa [hx,F,err,f] using Reflect.plus_dvd (by omega) h (Nat.zero_le k) le_rfl
  have hs : shared d X n k ∣ (E m n k A B 1).natAbs ∧
      shared d X n k ∣ (F m n k A B 1).natAbs := by
    unfold shared
    split
    · rename_i ho
      obtain ⟨h₁,h₂⟩ := Reflect.shared hm hd hx ho h 0
      exact ⟨Int.natCast_dvd.mp h₁,Int.natCast_dvd.mp h₂⟩
    · simp
  constructor
  · refine Nat.lcm_dvd (Nat.lcm_dvd ?_ hs.1) ?_
    · apply pivot_neighbors (by omega) (residual_dvd _ _ _) (residual_dvd _ _ _) _ _
        (Int.natCast_dvd.mp hp)
      · exact Int.natCast_dvd.mp (Recurrence.minus_dvd hm h (by omega) (by omega) le_rfl)
      · exact Int.natCast_dvd.mp (Recurrence.plus_dvd hm h (by omega) le_rfl)
    · simpa using pencil ha h 1 0
  · refine Nat.lcm_dvd (Nat.lcm_dvd ?_ hs.2) ?_
    · apply pivot_neighbors (by omega) (residual_dvd _ _ _) (residual_dvd _ _ _) _ _
        (Int.natCast_dvd.mp hq)
      · simpa [hx] using
          Int.natCast_dvd.mp (Reflect.minus_dvd (by omega) h (by omega : 1 ≤ k) le_rfl)
      · simpa [hx] using
          Int.natCast_dvd.mp (Reflect.plus_dvd (by omega) h (by omega : 1 ≤ k) le_rfl)
    · simpa using pencil ha h 0 1

theorem lower (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 2 ≤ k) (hd : k < d)
    (ha : 0 < A) (hab : A < B) (h : prodI m k * A = prodI n k * B) :
    (needE m n k d X A B : ℤ) ≤ E m n k A B 1 ∧
    (needF m n k d X A B : ℤ) ≤ F m n k A B 1 := by
  obtain ⟨he,hf⟩ := both hm hx hk hd ha h
  exact ⟨Int.le_of_dvd (Recurrence.positive (by omega) hab h (by omega)) (Int.natCast_dvd.mpr he),
    Int.le_of_dvd (Reflect.positive (by omega) hab h (by omega)) (Int.natCast_dvd.mpr hf)⟩

/-- 两侧不能独立取值。奇数长度的两条同时上界。 -/
theorem odd (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 2 ≤ k) (hd : k < d)
    (ho : Odd k) (ha : 0 < A) (hab : A < B) (h : prodI m k * A = prodI n k * B) :
    let P : ℤ := needE m n k d X A B
    let Q : ℤ := needF m n k d X A B
    k * P + Q ≤ ((k : ℤ) ^ 2 - 1) * d * (B + (A : ℤ)) ∧
    P + k * Q ≤ ((k : ℤ) ^ 2 - 1) * X * ((B : ℤ) - A) := by
  obtain ⟨he,hf⟩ := lower hm hx hk hd ha hab h
  have ed : (m : ℤ) - n = d := by omega
  have ex : center m n k = X := by unfold center; omega
  intro P Q
  constructor
  · refine (add_le_add (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)) hf).trans_eq ?_
    simp only [E,F,err,f,ed,ex,ho.neg_one_pow]
    ring
  · refine (add_le_add he (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg k))).trans_eq ?_
    simp only [E,F,err,f,ed,ex,ho.neg_one_pow]
    ring

theorem even (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 2 ≤ k) (hd : k < d)
    (ho : Even k) (ha : 0 < A) (hab : A < B) (h : prodI m k * A = prodI n k * B) :
    (needE m n k d X A B : ℤ) + needF m n k d X A B ≤
      ((X : ℤ) + d) * (k * (B + (A : ℤ)) - ((B : ℤ) - A)) := by
  obtain ⟨he,hf⟩ := lower hm hx hk hd ha hab h
  refine (add_le_add he hf).trans_eq ?_
  simp only [E,F,err,f,show (m : ℤ) - n = d by omega,
    show center m n k = X by unfold center; omega,ho.neg_one_pow]
  ring

/-- 将正向下界放回高度估计，保留原来被舍去的正余项。 -/
theorem height (hm : m = n + d) (hx : X = m + n + k + 1) (hk : 2 ≤ k)
    (hd : k < d) (hX : k * d ≤ X) (he : lcmInterval m k = lcmInterval n k) :
    (needE m n k d X (coef n m k) (coef m n k) + X) ^ 2 ≤
      (1 + 4 * budget k d X) * (k * d) ^ 2 := by
  let A := coef n m k
  let B := coef m n k
  let P := needE m n k d X A B
  have hs : A < B := strict (by omega) (by omega) he
  have h := (lower hm hx hk hd (coef_pos n m k) hs ((exact_ratio m n k).mp he)).1
  have hv : P + X * (B - A) ≤ k * d * (A + B) := by
    zify [hs.le]
    change (P : ℤ) ≤ E m n k A B 1 at h
    simp only [E,err,f,show center m n k = X by unfold center; omega,
      show (m : ℤ) - n = d by omega] at h
    linarith
  have hb : A * B ≤ budget k d X :=
    Nat.le_of_dvd (budget_pos _ _ _) (squeeze hm hx (by omega) (by omega))
  have ht : (A + B) ^ 2 = (B - A) ^ 2 + 4 * (A * B) := by zify [hs.le]; ring
  have hh := Nat.pow_le_pow_left hv 2
  rw [mul_pow (k * d),ht,mul_add] at hh
  have e₁ : 2 * P * X ≤ 2 * P * (X * (B - A)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right X (by omega))
  have e₂ : (k * d) ^ 2 * (B - A) ^ 2 + X ^ 2 ≤ (X * (B - A)) ^ 2 + (k * d) ^ 2 := by
    have h₁ := Nat.pow_le_pow_left hX 2
    have h₂ : 1 ≤ (B - A) ^ 2 := by
      simpa using Nat.pow_le_pow_left (show 1 ≤ B - A by omega) 2
    rw [mul_pow]
    zify [hs.le] at h₁ h₂ ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  change (P + X) ^ 2 ≤ _
  nlinarith only [hh,e₁,e₂,Nat.mul_le_mul_left ((k * d) ^ 2 * 4) hb]

end Erdos677.Coupled
