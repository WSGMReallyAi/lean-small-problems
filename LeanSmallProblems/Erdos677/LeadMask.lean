module

public import LeanSmallProblems.Erdos677.LeadLift

/-!
# 任意保留格集的单格消去

X、Y 分别是带单位修正的两个偏导数，Z 收集同时在两个方向消失的项。
算出读数模 W 的整个像。允许某个方向完全没有自由系数。
-/

@[expose] public section
namespace Erdos677.LeadMask

variable {A B n m : ℕ} {x y z W a b r : ℤ}

def reduced (A m : ℕ) := A / A.gcd m

def weight (A B n m : ℕ) := (reduced A m).lcm (reduced B n)

theorem reduce (hm : 0 < m) : (A : ℤ) ∣ (m : ℤ) * x ↔ (reduced A m : ℤ) ∣ x := by
  have hp := Nat.gcd_pos_of_pos_right A hm
  have h := Nat.coprime_div_gcd_div_gcd hp
  rw [Int.natCast_dvd,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,reduced]
  constructor
  · intro hd
    apply h.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hp).mp
    rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  intro hd
  have ht := Nat.mul_dvd_mul_left (A.gcd m) hd
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at ht
  exact ht.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) _)

/-- 两次消去得到 q 与 q + Wz 时，可以换成一个同时满足两个整除的 q'。 -/
theorem align (hx : (A : ℤ) ∣ x) (hy : (B : ℤ) ∣ x + W * z) :
    ∃ q t : ℤ, (A.lcm B : ℤ) ∣ q ∧ q = x + W * t := by
  by_cases h0 : A = 0
  · subst A
    simp only [Nat.cast_zero, zero_dvd_iff] at hx
    exact ⟨0,0,dvd_zero _,by simp [hx]⟩
  let g := A.gcd B
  let u := A / g
  let v := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h0)
  have hu : g * u = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : g * v = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : Int.gcd u v = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨i,j,h⟩ := LeadLift.linear.mp
    (show (Int.gcd u v : ℤ) ∣ (1 : ℤ) by simp [hc])
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  let q := i * u * (x + W * z) + j * v * x
  have ha : (A : ℤ) ∣ q := by
    refine ⟨i * v * d + j * v * c,?_⟩
    unfold q
    rw [hd,hc,← hu,← hv]
    push_cast
    ring
  have hb : (B : ℤ) ∣ q := by
    refine ⟨i * u * d + j * u * c,?_⟩
    unfold q
    rw [hd,hc,← hu,← hv]
    push_cast
    ring
  refine ⟨q,i * u * z,Int.natCast_dvd.mpr
    (Nat.lcm_dvd (Int.natCast_dvd.mp ha) (Int.natCast_dvd.mp hb)),?_⟩
  unfold q
  linear_combination -x * h

/-- 实际过点条件化为一行方程时，余数像的充要条件。 -/
theorem exact (hn : 0 < n) (hm : 0 < m) (hc : n.Coprime m) :
    (∃ x y z s : ℤ, (A : ℤ) ∣ x ∧ (B : ℤ) ∣ y ∧
      (n : ℤ) * x + (m : ℤ) * y + W * n * m * z = 0 ∧
      r = b * x + a * y + W * s) ↔
    (W.gcd ((b * m - a * n) * weight A B n m) : ℤ) ∣ r := by
  rw [LeadLift.linear]
  constructor
  · rintro ⟨x,y,z,s,hx,hy,he,hr⟩
    have hg : Int.gcd m n = 1 := by
      rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast]
      exact hc.symm
    obtain ⟨q,rfl⟩ := Int.dvd_of_dvd_mul_left_of_gcd_one
      (show (m : ℤ) ∣ x * n from ⟨-y-W*n*z,by linear_combination he⟩) hg
    have hq : y = -(n : ℤ) * (q + W * z) := by
      apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by positivity)
      linear_combination he
    rw [hq,neg_mul,dvd_neg] at hy
    obtain ⟨q',t,ht,eq⟩ := align ((reduce hm).mp hx) ((reduce hn).mp hy)
    change (weight A B n m : ℤ) ∣ q' at ht
    obtain ⟨d,hd⟩ := ht
    refine ⟨s - a * n * z - (b * m - a * n) * t,d,?_⟩
    rw [hr,hq]
    linear_combination (b * m - a * n) * (hd - eq)
  rintro ⟨s,d,hr⟩
  let q := (weight A B n m : ℤ) * d
  refine ⟨(m : ℤ) * q,-(n : ℤ) * q,0,s,(reduce hm).mpr ?_,?_,by ring,?_⟩
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (by
      rw [Int.natAbs_natCast]; exact Nat.dvd_lcm_left _ _)) _
  · rw [neg_mul,dvd_neg]
    apply (reduce hn).mpr
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (by
      rw [Int.natAbs_natCast]; exact Nat.dvd_lcm_right _ _)) _
  · rw [hr]
    unfold q
    ring

end Erdos677.LeadMask
