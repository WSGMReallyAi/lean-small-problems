module

public import LeanSmallProblems.Erdos677.ChordBound
public import LeanSmallProblems.Erdos677.AdjustedRatio
public import LeanSmallProblems.Erdos677.RaySearch

/-!
# 固定中心比例时的整数平方区间

真解在 t = g² 处严格越过分界。任何已经越过分界的 t 都满足
3 y² < 3 q² t + 2(k-1)(k-2)。无需选定高度带或有理近似。
-/

@[expose] public section
namespace Erdos677.Ray
open RatioGap

variable {m n k A B p q g t : ℕ}

private lemma positive (n k : ℕ) : 0 < prodI n k := by
  rw [← prod_Ioc_eq_prodI]
  exact prod_Ioc_pos _ _

theorem past (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) :
    A ^ 2 * adj m k ^ k < B ^ 2 * adj n k ^ k := by
  apply Nat.lt_of_mul_lt_mul_right (a := prodI n k ^ 2)
  have ht := Nat.mul_lt_mul_of_pos_left (adj_ratio_strict hk hm) (pow_pos ha 2)
  have hu := congrArg (· ^ 2) he
  rw [mul_pow,mul_pow] at hu
  linarith only [ht,congrArg (· * adj n k ^ k) hu]

theorem chord_upper (hk : 0 < k) (hm : n ≤ m)
    (he : prodI m k * A = prodI n k * B) :
    let Z := 3 * center n k ^ 2 * floorSq n k
    let W := center m k ^ 2 - center n k ^ 2
    let U := 3 * floorSq n k + (k ^ 2 - 1)
    B ^ 2 * Z ^ k ≤ A ^ 2 * (Z + W * U) ^ k := by
  intro Z W U
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (positive n k) 2)
  rw [← mul_assoc,← mul_pow,← he,mul_pow]
  simpa only [Z,W,U,mul_left_comm,mul_comm,mul_assoc] using
    Nat.mul_le_mul_left (A ^ 2) (chord_bound hk hm)

private lemma cross_lt {a b Z V : ℕ} (hk : 0 < k) (hz : 0 < Z)
    (hl : A ^ 2 * a ^ k < B ^ 2 * b ^ k) (hu : B ^ 2 * Z ^ k ≤ A ^ 2 * V ^ k) :
    a * Z < b * V := by
  have hh : A ^ 2 * a ^ k * Z ^ k < A ^ 2 * V ^ k * b ^ k :=
    (Nat.mul_lt_mul_of_pos_right hl (pow_pos hz k)).trans_le
      (by rw [mul_right_comm (B ^ 2)]; exact Nat.mul_le_mul_right _ hu)
  rw [mul_assoc,mul_assoc,← mul_pow,← mul_pow,mul_comm V b] at hh
  exact (Nat.pow_lt_pow_iff_left hk.ne').mp (Nat.lt_of_mul_lt_mul_left hh)

private lemma chord_cross {P Q G C F : ℕ}
    (hp : Q ≤ P) (hc : C < 3 * Q * t)
    (hh : (3 * P * t - C) * (3 * (Q * G) * F) <
      (3 * Q * t - C) * (3 * (Q * G) * F + (P * G - Q * G) * (3 * F + C))) :
    3 * F + C < 3 * Q * t := by
  by_contra! h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  let b := 3 * Q * t - C
  have hb : b + C = 3 * Q * t := Nat.sub_add_cancel hc.le
  have hi : b ≤ 3 * F := by omega
  have hv : b * (3 * F + C) ≤ 3 * t * (3 * Q * F) := by
    linarith only [Nat.mul_le_mul_left C hi,congrArg (fun x ↦ x * (3 * F)) hb]
  rw [show 3 * (Q + r) * t - C = b + 3 * r * t by
    rw [mul_add,add_mul]; omega,add_mul Q r,Nat.add_sub_cancel_left] at hh
  change _ < b * _ at hh
  linarith only [hh,Nat.mul_le_mul_left (r * G) hv]

/-- 无须假定 t 为平方数。 -/
theorem close (hk : 3 ≤ k) (hm : n ≤ m)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : crosses p q k A B t) :
    3 * center n k ^ 2 < 3 * q ^ 2 * t + 2 * (k - 1) * (k - 2) := by
  have h₀ : 0 < k := by omega
  have hg : 0 < g := Nat.pos_of_mul_pos_left
    (show 0 < q * g by rw [← hy]; unfold center; omega)
  have hq : q ≤ p := Nat.le_of_mul_le_mul_right
    (by rw [← hx,← hy]; unfold center; omega) hg
  have hz : 0 < 3 * center n k ^ 2 * floorSq n k := by
    rw [floorSq_eq n h₀]
    unfold center
    positivity
  have hw := cross_lt h₀ hz ht.2 (chord_upper h₀ hm he)
  rw [hx,hy,mul_pow q g,mul_pow p g] at hw
  have hr := chord_cross (Nat.pow_le_pow_left hq 2) ht.1 hw
  have hf : floorSq n k + (k - 1)^2 = center n k ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (by unfold center; omega) 2)
  have hK : 3 * (k - 1)^2 = (k ^ 2 - 1) + 2 * (k - 1) * (k - 2) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + u - 1 = u + 2 by omega,show 3 + u - 2 = u + 1 by omega]
    have hu : 1 ≤ (3 + u)^2 := by nlinarith
    linarith only [Nat.sub_add_cancel hu]
  omega

theorem true_cross (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    crosses p q k A B (g ^ 2) := by
  have hu := past hk hm ha he
  unfold crosses
  rw [mul_assoc 3 (p ^ 2),mul_assoc 3 (q ^ 2),← mul_pow,← mul_pow,← hx,← hy]
  have hh : k ^ 2 ≤ center n k ^ 2 :=
    Nat.pow_le_pow_left (by unfold center; omega) 2
  have := pow_pos (by omega : 0 < k) 2
  exact ⟨by omega,hu⟩

theorem leading (hp : q ≤ p) (h : crosses p q k A B t) :
    A ^ 2 * (p ^ 2) ^ k < B ^ 2 * (q ^ 2) ^ k := by
  obtain ⟨hh,ht⟩ := h
  have he : p ^ 2 * (3 * q ^ 2 * t - (k ^ 2 - 1)) ≤
      q ^ 2 * (3 * p ^ 2 * t - (k ^ 2 - 1)) := by
    have hw := Nat.mul_le_mul_right (k ^ 2 - 1) (Nat.pow_le_pow_left hp 2)
    rw [Nat.mul_sub,Nat.mul_sub (q ^ 2),show p ^ 2 * (3 * q ^ 2 * t) =
      q ^ 2 * (3 * p ^ 2 * t) by ring]
    exact Nat.sub_le_sub_left hw _
  apply Nat.lt_of_mul_lt_mul_right (a := (3 * q ^ 2 * t - (k ^ 2 - 1)) ^ k)
  have hu := Nat.pow_le_pow_left he k
  rw [mul_pow,mul_pow (q ^ 2)] at hu
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro e; simp [e] at hh)
  linarith only [Nat.mul_le_mul_left (A ^ 2) hu,
    Nat.mul_lt_mul_of_pos_right ht (show 0 < (q ^ 2) ^ k by positivity)]

theorem bracket (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    first p q k A B ≤ g ^ 2 ∧
    3 * center n k ^ 2 < 3 * q ^ 2 * first p q k A B + 2 * (k - 1) * (k - 2) := by
  have hy' : 0 < q * g := by rw [← hy]; unfold center; omega
  have hp : q ≤ p :=
    Nat.le_of_mul_le_mul_right (by rw [← hx,← hy]; unfold center; omega)
      (Nat.pos_of_mul_pos_left hy')
  have h := true_cross hk hm ha he hx hy
  obtain ⟨hc,hf⟩ := first_spec hk (Nat.pos_of_mul_pos_right hy') hp (leading hp h)
  exact ⟨hf _ h,close hk hm.le he hx hy hc⟩

/-- 分母足够大时，无需预先指定剩余类。 -/
theorem big_den (hk : 3 ≤ k) (hm : n < m) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hq : 2 * (k - 1) * (k - 2) ≤ 3 * q ^ 2) :
    first p q k A B = g ^ 2 := by
  obtain ⟨hu,hl⟩ := bracket hk hm ha he hx hy
  rw [hy,mul_pow,← mul_assoc] at hl
  by_contra hn
  have := Nat.mul_le_mul_left (3 * q ^ 2) (Nat.succ_le_of_lt (lt_of_le_of_ne hu hn))
  rw [Nat.mul_succ] at this
  omega

end Erdos677.Ray
