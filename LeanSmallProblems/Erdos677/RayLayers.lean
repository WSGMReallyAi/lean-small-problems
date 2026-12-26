module

public import LeanSmallProblems.Erdos677.RayMoment

/-!
# 逐个偏移消去公共因子，再按任意模数约化

每对因子可以先除掉不同的平方 dᵢ²。之后对两侧共用的系数取模 M，
加权差仍保留 rM 的精度，其中 r 整除全部展开系数的差。适用于 w=1。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap PairedWindow

variable {ι : Type*} {S : Finset ι} {X Y X' Y' : ι → ℤ} {a b P Q r M : ℤ}

def mixed (S : Finset ι) (X Y : ι → ℤ) (P : ℤ) :=
  ∏ i ∈ S, (P * Y i + X i)

theorem coeff_dvd (hab : r ∣ b - a) (hp : r ∣ a * (P - Q)) (j : ℕ) :
    r ∣ b * Q ^ j - a * P ^ j := by
  rw [show b * Q ^ j - a * P ^ j = (b - a) * Q ^ j - a * (P ^ j - Q ^ j) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hab _)
    (hp.trans (mul_dvd_mul_left _ (sub_dvd_pow_sub_pow P Q j)))

private theorem mixed_expansion [DecidableEq ι] :
    b * mixed S X Y Q - a * mixed S X Y P =
    ∑ T ∈ S.powerset, (b * Q ^ T.card - a * P ^ T.card) *
      ((∏ i ∈ T, Y i) * ∏ i ∈ S \ T, X i) := by
  unfold mixed
  rw [prod_add (fun i ↦ Q * Y i) X, prod_add (fun i ↦ P * Y i) X,
    mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  simp only [prod_mul_distrib, prod_const]
  ring

/-- 所有坐标同时替换，允许 r 与 M 有公因子。 -/
theorem mixed_congr (hab : r ∣ b - a) (hp : r ∣ a * (P - Q))
    (hx : ∀ i ∈ S, X i ≡ X' i [ZMOD M]) (hy : ∀ i ∈ S, Y i ≡ Y' i [ZMOD M]) :
    b * mixed S X Y Q - a * mixed S X Y P ≡
      b * mixed S X' Y' Q - a * mixed S X' Y' P [ZMOD r * M] := by
  classical
  rw [mixed_expansion, mixed_expansion]
  apply Int.ModEq.sum
  intro T hT
  have h₁ : (∏ i ∈ T, Y i) ≡ ∏ i ∈ T, Y' i [ZMOD M] :=
    Int.ModEq.prod fun i hi ↦ hy i (mem_powerset.mp hT hi)
  have h₂ : (∏ i ∈ S \ T, X i) ≡ ∏ i ∈ S \ T, X' i [ZMOD M] :=
    Int.ModEq.prod fun i hi ↦ hx i (mem_sdiff.mp hi).1
  exact Int.ModEq.of_dvd (mul_dvd_mul_right (coeff_dvd hab hp T.card) M)
    (h₁.mul h₂).mul_left'

variable {m n k p q g A B : ℕ} {d t u : ℕ → ℕ}

private theorem layer_split (hx : center m k = p * g)
    (ht : ∀ i ∈ Ioc 0 (k / 2), d i * t i = k + 1 - 2 * i)
    (hu : ∀ i ∈ Ioc 0 (k / 2), d i * u i = g) :
    (∏ i ∈ Ioc 0 (k / 2), (d i : ℤ) ^ 2) *
        mixed (Ioc 0 (k / 2)) (fun i ↦ -((t i : ℤ) ^ 2)) (fun i ↦ (u i : ℤ) ^ 2)
          ((p : ℤ) ^ 2) =
      4 ^ (Ioc 0 (k / 2)).card * ↑(∏ i ∈ Ioc 0 (k / 2), pair m k i) := by
  unfold mixed
  rw [← prod_mul_distrib, ← prod_const, Nat.cast_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := (mem_Ioc.mp hi).2
  have hi₁ : 2 * i ≤ k + 1 := by omega
  have hi₂ : i ≤ k + 1 := by omega
  have hs : (p : ℤ) * (d i * (u i : ℤ)) = ↑(center m k) := by
    rw [← Nat.cast_mul, hu i hi, ← Nat.cast_mul, hx]
  calc
    _ = ((p : ℤ) * (d i * (u i : ℤ))) ^ 2 - ((d i : ℤ) * t i) ^ 2 := by ring
    _ = _ := by
      rw [hs, ← Nat.cast_mul, ht i hi]
      unfold center pair
      push_cast [Nat.cast_sub hi₁, Nat.cast_sub hi₂]
      ring

/-- 先逐对消去任意公共平方，保留精确等式。 -/
theorem layer_eq (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B)
    (ht : ∀ i ∈ Ioc 0 (k / 2), d i * t i = k + 1 - 2 * i)
    (hu : ∀ i ∈ Ioc 0 (k / 2), d i * u i = g) :
    let Z := mixed (Ioc 0 (k / 2)) (fun i ↦ -((t i : ℤ) ^ 2)) (fun i ↦ (u i : ℤ) ^ 2)
    ↑(B * q ^ (k % 2) : ℕ) * Z ((q : ℤ) ^ 2) = ↑(A * p ^ (k % 2) : ℕ) * Z ((p : ℤ) ^ 2) := by
  intro Z
  have hd : (∏ i ∈ Ioc 0 (k / 2), (d i : ℤ) ^ 2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    have hi' := (mem_Ioc.mp hi).2
    have hd₀ := Nat.pos_of_mul_pos_right
      (show 0 < d i * t i by rw [ht i hi]; omega)
    positivity
  apply mul_left_cancel₀ hd
  unfold Z
  rw [mul_left_comm, layer_split hy ht hu, mul_left_comm _ (↑(A * p ^ (k % 2) : ℕ) : ℤ),
    layer_split hx ht hu]
  have h := congrArg (Nat.cast : ℕ → ℤ) (paired_from_product hx hy he)
  rw [Nat.cast_mul, Nat.cast_mul (∏ i ∈ Ioc 0 (k / 2), pair n k i)] at h
  linear_combination -(4 : ℤ) ^ (Ioc 0 (k / 2)).card * h

/-- 所有中心层上的联合检验。M 任意，各 dᵢ 可独立选取。 -/
theorem layer_test {X Y : ℕ → ℤ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : ∀ i ∈ Ioc 0 (k / 2), d i * t i = k + 1 - 2 * i)
    (hu : ∀ i ∈ Ioc 0 (k / 2), d i * u i = g)
    (hX : ∀ i ∈ Ioc 0 (k / 2), -((t i : ℤ) ^ 2) ≡ X i [ZMOD M])
    (hY : ∀ i ∈ Ioc 0 (k / 2), (u i : ℤ) ^ 2 ≡ Y i [ZMOD M]) :
    let A := coef n m k
    let B := coef m n k
    let Z := mixed (Ioc 0 (k / 2)) X Y
    (budgetContent k A B p q : ℤ) * M ∣
      ↑(B * q ^ (k % 2) : ℕ) * Z ((q : ℤ) ^ 2) - ↑(A * p ^ (k % 2) : ℕ) * Z ((p : ℤ) ^ 2) := by
  intro A B Z
  let r := budgetContent k A B p q
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hlt : A * p ^ (k % 2) < B * q ^ (k % 2) :=
    budget_power_gap hk hm he hx hy (by omega)
  have hr₁ : (r : ℤ) ∣ ↑(B * q ^ (k % 2) : ℕ) - ↑(A * p ^ (k % 2) : ℕ) := by
    rw [← Nat.cast_sub hlt.le]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hr₂ : (r : ℤ) ∣ ↑(A * p ^ (k % 2) : ℕ) * ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub (Nat.pow_le_pow_left hp 2), ← Nat.cast_mul]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h := Int.modEq_iff_dvd.mp (mixed_congr hr₁ hr₂ hX hY)
  have hh := layer_eq hx hy ((exact_ratio m n k).mp he) ht hu
  dsimp only at hh
  rw [hh, sub_self, sub_zero] at h
  exact h

def trimSquare (L x : ℕ) : ℤ := if L ∣ x then 0 else (x : ℤ) ^ 2

theorem trim_mod (L x : ℕ) : (x : ℤ) ^ 2 ≡ trimSquare L x [ZMOD (L : ℤ) ^ 2] := by
  unfold trimSquare
  split
  · rename_i h
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_zero]
    exact pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr h) _
  · exact Int.ModEq.refl _

def layerProduct (k g L : ℕ) (P : ℤ) :=
  let τ := fun i ↦ k + 1 - 2 * i
  let d := fun i ↦ g.gcd (τ i)
  mixed (Ioc 0 (k / 2)) (fun i ↦ -trimSquare L (τ i / d i))
    (fun i ↦ trimSquare L (g / d i)) P

/-- 取 L 为素数幂时，仅保留赋值之差小于其指数的双项因子。
其余因子只剩一项。L 与约化尺度没有互相整除的要求。 -/
theorem trim_test (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) (L : ℕ) :
    let A := coef n m k
    let B := coef m n k
    (budgetContent k A B p q : ℤ) * (L : ℤ) ^ 2 ∣
      ↑(B * q ^ (k % 2) : ℕ) * layerProduct k g L ((q : ℤ) ^ 2) -
      ↑(A * p ^ (k % 2) : ℕ) * layerProduct k g L ((p : ℤ) ^ 2) := by
  let τ := fun i ↦ k + 1 - 2 * i
  let d := fun i ↦ g.gcd (τ i)
  exact layer_test (d := d) (t := fun i ↦ τ i / d i) (u := fun i ↦ g / d i)
    (X := fun i ↦ -trimSquare L (τ i / d i)) (Y := fun i ↦ trimSquare L (g / d i))
    hk hm he hx hy (fun _ _ ↦ Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))
    (fun _ _ ↦ Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
    (fun _ _ ↦ (trim_mod _ _).neg) (fun _ _ ↦ trim_mod _ _)

end Erdos677.Ray
