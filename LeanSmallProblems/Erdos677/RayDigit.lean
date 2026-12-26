module

public import LeanSmallProblems.Erdos677.RayReduced

/-!
# 配对积的一阶差商与额外的整除精度

两组因子之差共有一个因子 R。先提出 R，再对余下的差商取模 N。
即使 N 与 R 不互素，也可以从差值中读出 NR 的精度。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {ι : Type*} {S : Finset ι} {f h t : ι → ℤ} {c N R a b : ℤ}

/-- 有限乘积的差商。第二个等式保留了每个因子相对公共常数的一阶差。 -/
theorem product_digit (hf : ∀ i ∈ S, f i = h i - R * t i)
    (hh : ∀ i ∈ S, h i ≡ c [ZMOD N]) (hr : N ∣ R) :
    ∃ u : ℤ, (∏ i ∈ S, f i) = (∏ i ∈ S, h i) + R * u ∧
      N ∣ c * u + (∑ i ∈ S, t i) * (∏ i ∈ S, h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u, hu, hd⟩ := ih (fun j hj ↦ hf j (mem_insert_of_mem hj))
      (fun j hj ↦ hh j (mem_insert_of_mem hj))
    have hf₀ := hf i (mem_insert_self i S)
    have hh₀ := Int.modEq_iff_dvd.mp (hh i (mem_insert_self i S))
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let H := ∏ j ∈ S, h j
    let Z := ∑ j ∈ S, t j
    refine ⟨f i * u - t i * H, ?_, ?_⟩
    · rw [hu, hf₀]
      unfold H
      ring
    · change N ∣ c * (f i * u - t i * H) + (t i + Z) * (h i * H)
      rw [show c * (f i * u - t i * H) + (t i + Z) * (h i * H) =
        f i * (c * u + Z * H) + R * (t i * Z * H) - (c - h i) * (t i * H) by
          rw [hf₀]; ring]
      exact dvd_sub (dvd_add (hd.mul_left _) (hr.mul_right _)) (hh₀.mul_right _)

/-- 两组加权乘积相等时，可把 NR 的精度转移到一个线性式和第二乘积的积。 -/
theorem weighted_digit (hf : ∀ i ∈ S, f i = h i - R * t i)
    (hh : ∀ i ∈ S, h i ≡ c [ZMOD N]) (hr : N ∣ R)
    (he : (∏ i ∈ S, f i) * a = (∏ i ∈ S, h i) * b) :
    N * R * a ∣ (∏ i ∈ S, h i) * (c * (b - a) + R * a * (∑ i ∈ S, t i)) := by
  obtain ⟨u, hu, hw⟩ := product_digit hf hh hr
  rw [hu] at he
  rw [show (∏ i ∈ S, h i) * (c * (b - a) + R * a * (∑ i ∈ S, t i)) =
    R * (c * u + (∑ i ∈ S, t i) * (∏ i ∈ S, h i)) * a by
      linarith only [congrArg (· * c) he]]
  rw [mul_comm N]
  exact mul_dvd_mul (mul_dvd_mul_left R hw) (dvd_refl a)

variable {m n k p q g A B T j : ℕ}

def offsetMoment (k : ℕ) := ∑ i ∈ Ioc 0 (k / 2), offsetQuot k i ^ 2

theorem centered_coprime (k g q : ℕ) :
    IsCoprime (↑(reducedScale g k ^ 2 : ℕ) : ℤ) (centeredProduct k g q) := by
  apply IsCoprime.prod_right
  intro i _
  have h := (((scale_coprime g k).pow_left 2).pow_right 2).isCoprime
  rw [Nat.cast_pow (offsetUnit g k)] at h
  convert h.add_mul_left_right (-((q : ℤ) * offsetQuot k i) ^ 2) using 1
  push_cast
  ring

def sqScale (g k : ℕ) := reducedScale g k ^ 2

def sqUnit (g k : ℕ) := offsetUnit g k ^ 2

def sqGap (p q : ℕ) := p ^ 2 - q ^ 2

def correction (k g p q : ℕ) := sqScale g k * sqGap p q * offsetMoment k

/-- 模数可以是 N²(p²−q²) 的任意因子，只要所有素因子都来自 N。 -/
def admissiblePower (k g p q D : ℕ) : Prop :=
  D ∣ sqScale g k * (sqScale g k * sqGap p q) ∧ ∃ j : ℕ, D ∣ sqScale g k ^ j

theorem unit_coprime {D : ℕ} (hd : admissiblePower k g p q D) :
    D.Coprime (sqUnit g k) := by
  obtain ⟨j,hj⟩ := hd.2
  exact Nat.Coprime.of_dvd_left hj ((((scale_coprime g k).pow_left 2).pow_right 2).pow_left j)

theorem centered_raw (hp : q ≤ p)
    (he : centeredProduct k g p * A = centeredProduct k g q * B) :
    (↑(sqScale g k * (sqScale g k * sqGap p q) * A : ℕ) : ℤ) ∣ centeredProduct k g q *
      ((sqUnit g k : ℤ) * (↑B - ↑A) + ↑(correction k g p q) * ↑A) := by
  let f (r i : ℕ) := (offsetUnit g k : ℤ) ^ 2 -
      ((r : ℤ) * reducedScale g k * offsetQuot k i) ^ 2
  let R : ℤ := ↑(sqScale g k * sqGap p q)
  let t (i : ℕ) : ℤ := ↑(offsetQuot k i ^ 2 : ℕ)
  let S := Ioc 0 (k / 2)
  have hf (i : ℕ) (_ : i ∈ S) : f p i = f q i - R * t i := by
    unfold f R t sqScale sqGap
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left hp 2)]
    ring
  have hh (i : ℕ) (_ : i ∈ S) : f q i ≡ ↑(sqUnit g k) [ZMOD ↑(sqScale g k)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨((q : ℤ) * offsetQuot k i) ^ 2, ?_⟩
    unfold f sqScale sqUnit
    push_cast
    ring
  have hr : (sqScale g k : ℤ) ∣ R := by
    unfold R
    exact_mod_cast dvd_mul_right _ _
  have hx := weighted_digit (a := A) (b := B) hf hh hr he
  have hz : ∑ i ∈ S, t i = (offsetMoment k : ℤ) := by
    unfold offsetMoment t S
    rw [Nat.cast_sum]
  rw [hz] at hx
  rw [Nat.cast_mul, Nat.cast_mul]
  unfold correction
  change _ ∣ (∏ i ∈ S, f q i) * _
  convert hx using 2
  unfold R
  push_cast
  ring

theorem centered_digit {D : ℕ} (hp : q ≤ p) (hd : admissiblePower k g p q D)
    (he : centeredProduct k g p * A = centeredProduct k g q * B) :
    sqUnit g k * A ≡ sqUnit g k * B + correction k g p q * A [MOD D] := by
  obtain ⟨j,hj⟩ := hd.2
  have hc : IsCoprime (D : ℤ) (centeredProduct k g q) := by
    apply IsCoprime.of_isCoprime_of_dvd_left ((centered_coprime k g q).pow_left (m := j))
    exact_mod_cast hj
  have hx := hc.dvd_of_dvd_mul_left ((show (D : ℤ) ∣
    ↑(sqScale g k * (sqScale g k * sqGap p q) * A : ℕ) by exact_mod_cast hd.1.mul_right A).trans
      (centered_raw hp he))
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  convert hx using 1
  push_cast
  ring

/-- 任意精确的加权连续乘积等式都服从这一余数限制。 -/
theorem product_lift {D : ℕ} (hp : q ≤ p) (hd : admissiblePower k g p q D)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (he : prodI m k * A = prodI n k * B) :
    sqUnit g k * (A * p ^ (k % 2)) ≡ sqUnit g k * (B * q ^ (k % 2)) +
      correction k g p q * (A * p ^ (k % 2)) [MOD D] :=
  centered_digit hp hd (centered_pairs hx hy (paired_from_product hx hy he))

theorem square_power {T : ℕ} (ht : T ∣ sqGap p q) (hw : T ∣ sqScale g k ^ j) :
    admissiblePower k g p q (sqScale g k * (sqScale g k * T)) := by
  refine ⟨mul_dvd_mul_left _ (mul_dvd_mul_left _ ht), j + 1 + 1, ?_⟩
  rw [pow_succ', pow_succ' _ j]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ hw)

end Erdos677.Ray
