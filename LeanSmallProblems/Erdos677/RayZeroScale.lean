module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 零分支等价于一个只依赖长度及所选 D 的平方整除

若单位分支全部失败，实际中心尺度进入长度控制的约数族，且约化尺度的四次幂
必须整除周期差。该约束不使用起点高度上界。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g t G N H K D : ℕ}

/-- δ = gcd(H,N) 时，保留 D² 的完整精度。 -/
theorem zero_cancel (hn : 0 < N) (hv : K.gcd N = H.gcd N) (hd : D.Coprime H) :
    reducedMod N K * D ^ 2 ∣ t ^ 2 ↔ N * D ^ 2 ∣ t ^ 2 * H := by
  let δ := H.gcd N
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right _ hn
  have hz : δ * (reducedMod N K * D ^ 2) = N * D ^ 2 := by
    rw [← mul_assoc, reducedMod, hv, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have he : H.gcd (N * D ^ 2) = δ := by
    rw [Nat.gcd_comm, (hd.pow_left 2).gcd_mul_right_cancel, Nat.gcd_comm]
  rw [← Nat.mul_dvd_mul_iff_left hδ, hz, mul_comm δ]
  constructor
  · intro h
    exact h.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))
  · intro h
    rw [← he, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h (dvd_mul_left _ _)

/-- 消去上限 G 的公共因子，先保留较强的 gcd(G,L*) 界。 -/
theorem zero_transport (hG : 0 < G) (ht : 0 < t) (he : g * t = G) :
    sqScale G k * D ^ 2 ∣ t ^ 2 * H ↔
      (g * D) ^ 2 ∣ (G.gcd (offsetLcm k)) ^ 2 * H := by
  let C := G.gcd (offsetLcm k)
  have hc : 0 < C := Nat.gcd_pos_of_pos_left _ hG
  have hw : C * reducedScale G k = G := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [← Nat.mul_dvd_mul_iff_left (pow_pos hc 2), ← mul_assoc, sqScale, ← mul_pow, hw,
    mul_left_comm (C ^ 2), ← Nat.mul_dvd_mul_iff_left (pow_pos ht 2) (b := (g * D) ^ 2),
    ← mul_pow t, mul_left_comm t g, ← mul_assoc g t, he, mul_pow G]

/-- D 与剩余偏移分母互素时，可把 gcd(G,L*) 换为 L* 而保持等价。 -/
theorem zero_length_iff (hG : 0 < G) (ht : 0 < t) (he : g * t = G)
    (hu : D.Coprime (sqUnit G k)) :
    sqScale G k * D ^ 2 ∣ t ^ 2 * H ↔ (g * D) ^ 2 ∣ offsetLcm k ^ 2 * H := by
  let C := G.gcd (offsetLcm k)
  have hv : C * offsetUnit G k = offsetLcm k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h₁ : (sqScale G k * D ^ 2).Coprime (sqUnit G k) :=
    (((scale_coprime G k).pow_left 2).pow_right 2).mul_left (hu.pow_left 2)
  constructor
  · intro h
    exact ((zero_transport hG ht he).mp h).trans
      (mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) _) (dvd_refl H))
  · intro h
    apply h₁.dvd_of_dvd_mul_left
    rw [mul_left_comm (sqUnit G k), zero_transport hG ht he, ← mul_assoc, sqUnit, ← mul_pow, hv]
    exact h

/-- 真实碰撞的零分支完全刻画。右侧的整数只依赖长度。 -/
theorem joint_zero_iff (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D)
    (ht : 0 < t) (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) :
    jointMod k (coef n m k) (coef m n k) p q D ∣ t ^ 2 ↔
      (g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k := by
  let A := coef n m k
  let B := coef m n k
  have hG : 0 < spanCap k A B p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  have hv := (unitCap_spec (I := A * B) (by omega : 2 ≤ k) (spanBudget_dvd k A B p q)
    (stripped_pos hk hm he hx hy)).1.1.2
  exact (zero_cancel (pow_pos (reducedScale_pos _ hG) _) (coeff_profile hG hv)
    (moment_coprime (by omega) hd.1)).trans (zero_length_iff hG ht hgt hd.2.2)

/-- 碰撞时，零分支还强制真实约化尺度的四次幂整除 J。 -/
theorem zero_fourth (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hz : (g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k) :
    reducedScale g k ^ 4 ∣ strippedDiff k (coef n m k) (coef m n k) p q := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hw := (scale_clear k _ hg).mpr
    ((pow_dvd_pow_of_dvd (dvd_mul_right g D) _).trans hz)
  have hh := moment_exact hk hm he hx hy
  rw [Nat.gcd_eq_right hw, ← sq, sqScale, ← pow_mul] at hh
  exact hh.symm.dvd.trans (Nat.gcd_dvd_left _ _)

/-- 任意高度。系数恒等式可以逐方向验证，零侧的整除目标不含方向或周期系数。 -/
theorem length_or_prime {j : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hd : usable k (coef n m k) (coef m n k) p q D) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let U := squareCeiling k A B p q
    let S := jointMod k A B p q D
    let R := jointRoot k A B p q D
    let F := scaledPoly k A B p q G
    U < 2 ^ (2 ^ j) → linearTail F S R →
    ((g * D) ^ 2 ∣ offsetLcm k ^ 2 * offsetMoment k ∧
      reducedScale g k ^ 4 ∣ strippedDiff k A B p q) ∨
      ∃ l ∈ S.primeFactors, ¬ (l : ℤ) ∣ R ∧ (↑((G / g) ^ 2 : ℕ) : ℤ) = liftRead F ⟨l,R⟩ j := by
  intro A B G U S R F hj hF
  obtain ⟨t,ht,hgt,hu,hf,hh⟩ := joint_recovery (fun _ : Empty ↦ 0) hk hm he hx hy
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hG : 0 < G := lt_of_lt_of_eq (Nat.mul_pos hg ht) hgt
  have hs := jointMod_pos hG hd.1
  rcases (hh D hd).1.sparse hs hu hf hj hF with hz | hb
  · have hd' := (joint_zero_iff hk hm he hx hy hd ht hgt).mp hz
    exact Or.inl ⟨hd',zero_fourth hk hm he hx hy hd'⟩
  · have ht' : G / g = t := Nat.div_eq_of_eq_mul_left hg (hgt.symm.trans (mul_comm _ _))
    rw [ht']
    exact Or.inr hb

end Erdos677.Ray
