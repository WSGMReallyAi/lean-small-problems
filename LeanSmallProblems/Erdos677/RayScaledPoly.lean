module

public import LeanSmallProblems.Erdos677.RayJointPin

/-!
# 以互补平方为变量的本原整系数多项式

固定正上界 G，令 g t = G。带入 x = t² 后，每一项都恢复为真实区间
对应偏移对乘 t²。所有偏移和 G 的逐项公因子平方可与周期系数内容同时
约去，无需互素。进一步取本原部分，保留全部整数根，并使常数项非零。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial Period RatioGap

variable {k A B p q g G m n t : ℕ}

/-- 每个坐标单独给出公共因子，各项之差另给一份全局因子。 -/
theorem weighted_prod_dvd {ι R : Type*} [CommRing R] {a b r : R}
    {U V d : ι → R} {S : Finset ι} (hab : r ∣ b - a)
    (hu : ∀ i ∈ S, d i ∣ U i) (hv : ∀ i ∈ S, d i ∣ V i)
    (hd : ∀ i ∈ S, r * d i ∣ a * (V i - U i)) :
    r * (∏ i ∈ S, d i) ∣ b * (∏ i ∈ S, V i) - a * (∏ i ∈ S, U i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hab
  | @insert i S hi ih =>
    have h₁ := ih (fun j hj ↦ hu j (mem_insert_of_mem hj))
      (fun j hj ↦ hv j (mem_insert_of_mem hj)) (fun j hj ↦ hd j (mem_insert_of_mem hj))
    have h₂ := prod_dvd_prod_of_dvd d U (fun j hj ↦ hu j (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi, prod_insert hi,
      show b * (V i * ∏ j ∈ S, V j) - a * (U i * ∏ j ∈ S, U j) =
        V i * (b * (∏ j ∈ S, V j) - a * ∏ j ∈ S, U j) +
        a * (V i - U i) * (∏ j ∈ S, U j) by ring]
    apply dvd_add
    · rw [mul_left_comm]
      exact mul_dvd_mul (hv i (mem_insert_self ..)) h₁
    · rw [← mul_assoc]
      exact mul_dvd_mul (hd i (mem_insert_self ..)) h₂

noncomputable def scaledPair (k G p i : ℕ) : ℤ[X] :=
  C ((p : ℤ) ^ 2 * (G : ℤ) ^ 2) - C ((↑(k + 1 - 2 * i : ℕ) : ℤ) ^ 2) * X

noncomputable def scaledRaw (k A B p q G : ℕ) : ℤ[X] :=
  C (↑(B * q ^ (k % 2) : ℕ) : ℤ) * (∏ i ∈ Ioc 0 (k / 2), scaledPair k G q i) -
  C (↑(A * p ^ (k % 2) : ℕ) : ℤ) * (∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i)

noncomputable def scaledPoly (k A B p q G : ℕ) : ℤ[X] :=
  (scaledRaw k A B p q G).primPart

private theorem scaled_eval_side (k g p t : ℕ) :
    (∏ i ∈ Ioc 0 (k / 2), scaledPair k (g*t) p i).eval ((t : ℤ) ^ 2) =
      ((t : ℤ) ^ 2) ^ (Ioc 0 (k / 2)).card *
        mixed (Ioc 0 (k / 2)) (fun i ↦ -((↑(k + 1 - 2 * i : ℕ) : ℤ) ^ 2))
          (fun _ ↦ (g : ℤ) ^ 2) ((p : ℤ) ^ 2) := by
  rw [eval_prod, mixed, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [scaledPair, eval_sub, eval_C, eval_mul, eval_X, Nat.cast_mul]
  ring

/-- 此等式只要求两个区间积的比值精确成立。 -/
theorem scaledRaw_root (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B) (hgt : g * t = G) :
    (scaledRaw k A B p q G).eval ((t : ℤ) ^ 2) = 0 := by
  have h := layer_eq (d := fun _ ↦ 1) (t := fun i ↦ k + 1 - 2 * i) (u := fun _ ↦ g)
    hx hy he (fun _ _ ↦ one_mul _) (fun _ _ ↦ one_mul _)
  dsimp only at h
  subst G
  rw [scaledRaw, eval_sub, eval_mul, eval_mul, eval_C, eval_C,
    scaled_eval_side, scaled_eval_side, mul_left_comm, h, mul_left_comm, sub_self]

private theorem scaled_zero_side (k A p G : ℕ) :
    (C (↑(A * p ^ (k % 2) : ℕ) : ℤ) *
      (∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i)).eval 0 =
      (↑(A * p ^ k : ℕ) : ℤ) * (G : ℤ) ^ (2 * (k / 2)) := by
  simp only [eval_mul, eval_C, eval_prod, scaledPair, eval_sub, eval_X, mul_zero,
    sub_zero, prod_const, Nat.card_Ioc, Nat.sub_zero, mul_pow, ← pow_mul,
    Nat.cast_mul, Nat.cast_pow]
  rw [← mul_assoc, mul_assoc (A : ℤ), ← pow_add, Nat.mod_add_div]

theorem scaledRaw_zero (k A B p q G : ℕ) :
    (scaledRaw k A B p q G).eval 0 =
      (↑(B * q ^ k : ℕ) - (↑(A * p ^ k : ℕ) : ℤ)) * (G : ℤ) ^ (2 * (k / 2)) := by
  rw [scaledRaw, eval_sub, scaled_zero_side, scaled_zero_side, sub_mul]

/-- 逐偏移约除量 dᵢ 只需同时整除 G 与偏移，不要求整除未知的 g。
周期系数内容与这些因子可有公共素因子，仍可同时约去。 -/
theorem scaledRaw_content {d : ℕ → ℕ} (hp : q ≤ p)
    (ha : A * p ^ (k % 2) ≤ B * q ^ (k % 2))
    (hd : ∀ i ∈ Ioc 0 (k / 2), d i ∣ G ∧ d i ∣ k + 1 - 2 * i) :
    (budgetContent k A B p q : ℤ) * (∏ i ∈ Ioc 0 (k / 2), (d i : ℤ) ^ 2) ∣
      (scaledRaw k A B p q G).content := by
  let r := budgetContent k A B p q
  have hr : (r : ℤ) ∣ ↑(B * q ^ (k % 2) : ℕ) - ↑(A * p ^ (k % 2) : ℕ) := by
    rw [← Nat.cast_sub ha]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hs : (r : ℤ) ∣ ↑(A * p ^ (k % 2) : ℕ) * ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) := by
    rw [← dvd_neg, ← mul_neg, neg_sub, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_sub (Nat.pow_le_pow_left hp 2), ← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hu (i : ℕ) (hi : i ∈ Ioc 0 (k / 2)) : (d i : ℤ) ^ 2 ∣ (G : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (hd i hi).1) _
  have hv (a i : ℕ) (hi : i ∈ Ioc 0 (k / 2)) : C ((d i : ℤ) ^ 2) ∣ scaledPair k G a i :=
    dvd_sub (_root_.map_dvd C (dvd_mul_of_dvd_right (hu i hi) _))
      (dvd_mul_of_dvd_left (_root_.map_dvd C
        (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (hd i hi).2) _)) _)
  rw [dvd_content_iff_C_dvd, map_mul, _root_.map_prod, scaledRaw]
  refine weighted_prod_dvd ?_ (hv p) (hv q) ?_
  · rw [← map_sub]
    exact _root_.map_dvd C hr
  · intro i hi
    rw [scaledPair, scaledPair, sub_sub_sub_cancel_right, ← map_sub,
      ← sub_mul, ← map_mul, ← map_mul, ← mul_assoc]
    exact _root_.map_dvd C (mul_dvd_mul hs (hu i hi))

/-- 允许约去任意整常数，只要商仍是整系数多项式。 -/
theorem scaledRaw_cancel {P : ℤ[X]} {r : ℤ}
    (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B) (hgt : g * t = G)
    (hG : 0 < G) (hgap : A * p ^ k < B * q ^ k)
    (hc : scaledRaw k A B p q G = C r * P) :
    P.eval ((t : ℤ) ^ 2) = 0 ∧ P.eval 0 ≠ 0 := by
  have hz : (scaledRaw k A B p q G).eval 0 ≠ 0 := by
    rw [scaledRaw_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (Int.ofNat_lt.mpr hgap).ne') (by positivity)
  have hh := scaledRaw_root hx hy he hgt
  rw [hc, eval_mul, eval_C] at hh hz
  exact ⟨(mul_eq_zero.mp hh).resolve_left (left_ne_zero_of_mul hz), right_ne_zero_of_mul hz⟩

theorem scaledPoly_of_pos (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hgt : g * t = G) (hG : 0 < G) :
    let P := scaledPoly k (coef n m k) (coef m n k) p q G
    P.eval ((t : ℤ) ^ 2) = 0 ∧ P.eval 0 ≠ 0 ∧ P.IsPrimitive := by
  obtain ⟨hr,hz⟩ := scaledRaw_cancel hx hy ((exact_ratio _ _ _).mp he) hgt hG
    (budget_power_gap hk hm he hx hy le_rfl) (eq_C_content_mul_primPart _)
  exact ⟨hr,hz,isPrimitive_primPart _⟩

/-- 给定方向与周期系数之后，这个本原多项式不依赖实际的中心尺度。 -/
theorem scaledPoly_spec (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hgt : g * t = spanCap k (coef n m k) (coef m n k) p q) :
    let A := coef n m k
    let B := coef m n k
    let P := scaledPoly k A B p q (spanCap k A B p q)
    P.eval ((t : ℤ) ^ 2) = 0 ∧ P.eval 0 ≠ 0 ∧ P.IsPrimitive :=
  scaledPoly_of_pos hk hm he hx hy hgt
    (unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _)))

/-- 本原常数项整除显式整数。这里可以直接取 dᵢ = gcd(G, k + 1 - 2i)。 -/
theorem scaledPoly_zero_dvd {d : ℕ → ℕ} (hp : q ≤ p)
    (ha : A * p ^ (k % 2) ≤ B * q ^ (k % 2)) (hb : A * p ^ k ≤ B * q ^ k)
    (hd : ∀ i ∈ Ioc 0 (k / 2), d i ∣ G ∧ d i ∣ k + 1 - 2 * i) :
    ((scaledPoly k A B p q G).eval 0).natAbs ∣
      ((B * q ^ k - A * p ^ k) * G ^ (2 * (k / 2))) /
        (budgetContent k A B p q * ∏ i ∈ Ioc 0 (k / 2), (d i) ^ 2) := by
  let D := budgetContent k A B p q * ∏ i ∈ Ioc 0 (k / 2), (d i) ^ 2
  let P := scaledRaw k A B p q G
  have hc : (D : ℤ) ∣ P.content := by
    simp only [D, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    exact scaledRaw_content hp ha hd
  have hz : (D : ℤ) * P.primPart.eval 0 ∣ P.eval 0 := by
    have h := congrArg (eval (0 : ℤ)) P.eq_C_content_mul_primPart
    rw [eval_mul, eval_C] at h
    exact (mul_dvd_mul_right hc _).trans h.symm.dvd
  change (D : ℤ) * P.primPart.eval 0 ∣ (scaledRaw k A B p q G).eval 0 at hz
  rw [scaledRaw_zero, ← Nat.cast_sub hb, ← Nat.cast_pow, ← Nat.cast_mul] at hz
  have h := Int.natAbs_dvd_natAbs.mpr hz
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  exact (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans h)).mpr h

end Erdos677.Ray
