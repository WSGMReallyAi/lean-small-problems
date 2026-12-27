module

public import LeanSmallProblems.Erdos677.RayLayers
public import LeanSmallProblems.Erdos677.RayResidue

/-!
# 用不同偏移的两两乘积加强一次同余

展开到一次项之后，每个余项至少使用两个不同的位置。
用这些位置对的公因数在原来的模数之外再获得一个平方。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {ι : Type*} {S : Finset ι} {a b P Q c r T : ℤ} {y : ι → ℤ}

def pairRemainder (S : Finset ι) (y : ι → ℤ) (c P Q a b : ℤ) :=
  c * (b * (∏ i ∈ S, (c - Q * y i)) - a * (∏ i ∈ S, (c - P * y i))) -
    c ^ S.card * (c * (b - a) - (b * Q - a * P) * ∑ i ∈ S, y i)

theorem pair_remainder (h : ∀ j : ℕ, r ∣ b * Q ^ j - a * P ^ j)
    (ht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → T ∣ y i * y j) :
    r * T ∣ pairRemainder S y c P Q a b := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty => simp [pairRemainder]
  | @insert i S hi ih =>
    have ht₀ : ∀ l ∈ S, ∀ j ∈ S, l ≠ j → T ∣ y l * y j :=
      fun l hl j hj ↦ ht l (mem_insert_of_mem hl) j (mem_insert_of_mem hj)
    have h₁ := ih h ht₀
    have h₂ := ih (a := a * P) (b := b * Q) (fun j ↦ by
      simpa only [pow_succ', ← mul_assoc] using h (j+1)) ht₀
    have hs : T ∣ y i * ∑ j ∈ S, y j := by
      rw [mul_sum]
      apply dvd_sum
      intro j hj
      exact ht i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
        rintro rfl
        exact hi hj)
    have he : pairRemainder (insert i S) y c P Q a b =
        c * pairRemainder S y c P Q a b - y i * pairRemainder S y c P Q (a*P) (b*Q) +
        c ^ S.card * ((b * Q ^ 2 - a * P ^ 2) * (y i * ∑ j ∈ S, y j)) := by
      unfold pairRemainder
      rw [prod_insert hi, prod_insert hi, sum_insert hi, card_insert_of_notMem hi, pow_succ]
      ring
    rw [he]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right (mul_dvd_mul (h 2) hs) _)

variable {k g G p q t D N v j : ℕ}

theorem squarefree_cancel {Z : ℤ} (hD : Squarefree D) (hn : 0 < N)
    (hc : N.Coprime v)
    (h : (↑(N * D) : ℤ) ^ 2 ∣ ((v : ℤ) ^ 2) ^ j * Z) :
    (↑(N * D) : ℤ) ^ 2 ∣ (v : ℤ) ^ 2 * Z := by
  let d := (N * D).gcd (v ^ j)
  have hd₁ : d ∣ D := by
    unfold d
    rw [(hc.pow_right j).gcd_mul_left_cancel]
    exact Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ v := (hD.squarefree_of_dvd hd₁).isRadical j v (Nat.gcd_dvd_right _ _)
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hn (Nat.pos_of_ne_zero hD.ne_zero))
  let u := N * D / d
  let z := v ^ j / d
  have hu : d * u = N * D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hz : d * z = v ^ j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hh : u.Coprime z := Nat.coprime_div_gcd_div_gcd hp
  have hb : (u : ℤ) ^ 2 ∣ Z := by
    apply ((hh.isCoprime.pow_left (m := 2)).pow_right (n := 2)).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (show (d : ℤ) ^ 2 ≠ 0 by positivity)).mp
    rw [← mul_assoc, ← mul_pow, ← mul_pow, ← Nat.cast_mul, ← Nat.cast_mul, hu, hz,
      Nat.cast_pow, pow_right_comm]
    exact h
  rw [← hu, Nat.cast_mul, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hd₂) _) hb

def pairFactor (k D : ℕ) : Prop :=
  Squarefree D ∧ ∀ i ∈ Ioc 0 (k / 2), ∀ j ∈ Ioc 0 (k / 2), i ≠ j →
    D ∣ offsetQuot k i * offsetQuot k j

theorem paired_precision {J E : ℤ} (hg : 0 < g) (hD : pairFactor k D) (hr : r ≠ 0)
    (he : centeredProduct k g p * a = centeredProduct k g q * b)
    (hd : b - a = r * J) (hp : a * ((p : ℤ) ^ 2 - (q : ℤ) ^ 2) = r * E) :
    (↑(sqScale g k * D) : ℤ) ^ 2 ∣ (sqUnit g k : ℤ) *
      ((sqUnit g k : ℤ) * J -
       (J * (q : ℤ) ^ 2 - E) * (sqScale g k : ℤ) * offsetMoment k) := by
  let S := Ioc 0 (k / 2)
  let N := sqScale g k
  let c : ℤ := (offsetUnit g k : ℤ) ^ 2
  let f (i : ℕ) := (N : ℤ) * (offsetQuot k i : ℤ) ^ 2
  have ht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (↑(N * D) : ℤ) ^ 2 ∣ f i * f j := by
    intro i hi j hj hij
    have hu := Nat.mul_dvd_mul_left N (hD.2 i hi j hj hij)
    have hz := pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hu) 2
    convert hz using 1
    unfold f
    push_cast
    ring
  have hf (s : ℕ) :
      (∏ i ∈ S, (c - (s : ℤ) ^ 2 * f i)) = centeredProduct k g s := by
    apply prod_congr rfl
    intro i _
    unfold c f N sqScale
    push_cast
    ring
  have hs : (∑ i ∈ S, f i) = (N : ℤ) * offsetMoment k := by
    simp only [f, S, offsetMoment, Nat.cast_sum, Nat.cast_pow, mul_sum]
  have ha : b * (q : ℤ) ^ 2 - a * (p : ℤ) ^ 2 = r * (J * (q : ℤ) ^ 2 - E) := by
    linear_combination (q : ℤ) ^ 2 * hd - hp
  have h := pair_remainder (c := c) (coeff_dvd (dvd_of_mul_right_eq _ hd.symm)
    (dvd_of_mul_right_eq _ hp.symm)) ht
  unfold pairRemainder at h
  rw [hf, hf, mul_comm b, mul_comm a, he, sub_self, mul_zero, zero_sub, dvd_neg, hd, ha, hs] at h
  apply squarefree_cancel (j := S.card) hD.1 (pow_pos (reducedScale_pos _ hg) 2)
    ((scale_coprime g k).pow_left 2)
  apply (mul_dvd_mul_iff_left hr).mp
  convert h using 1
  · rfl
  unfold c N sqUnit sqScale
  push_cast
  ring

variable {m n J K : ℕ}

theorem collision_precision (hk : 3 ≤ k) (hm : n + k ≤ m) (hD : pairFactor k D)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    let J := strippedDiff k A B p q
    let E := strippedSlope k A B p q
    (↑(sqScale g k * D) : ℤ) ^ 2 ∣ (sqUnit g k : ℤ) *
      ((sqUnit g k : ℤ) * J -
       ((J : ℤ) * (q : ℤ) ^ 2 - E) * (sqScale g k : ℤ) * offsetMoment k) := by
  intro A B J E
  let r := budgetContent k A B p q
  have hp : q ≤ p := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega))
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have ha : A * p ^ (k % 2) < B * q ^ (k % 2) := budget_power_gap hk hm he hx hy (by omega)
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt ha)
  refine paired_precision hg hD (show (r : ℤ) ≠ 0 by positivity)
    (centered_pairs hx hy (paired_from_product hx hy ((exact_ratio m n k).mp he))) ?_ ?_
  · rw [← Nat.cast_sub ha.le, ← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → ℤ) (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  · rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub (Nat.pow_le_pow_left hp 2),
      ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → ℤ) (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

theorem pair_transport (hg : 0 < g) (hgt : g * t = G)
    (hK : G ^ 2 * K = offsetLcm k ^ 2 * J)
    (h : (↑(sqScale g k * D) : ℤ) ^ 2 ∣ (sqUnit g k : ℤ) *
      ((sqUnit g k : ℤ) * J - (sqScale g k : ℤ) * b)) :
    (↑(sqScale G k * D ^ 2) : ℤ) ∣ (sqUnit G k : ℤ) * t ^ 2 * ((K : ℤ) * t ^ 2 - b) := by
  have hu := complement_clear hg hgt hK
  have hw : sqUnit g k * sqScale G k = sqScale g k * (sqUnit G k * t ^ 2) := by
    apply complement_clear hg hgt
    let d := G.gcd (offsetLcm k)
    have hd : d * reducedScale G k = G := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hv : d * offsetUnit G k = offsetLcm k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    unfold sqUnit sqScale
    have hh : G * offsetUnit G k = offsetLcm k * reducedScale G k := by
      calc
        _ = d * reducedScale G k * offsetUnit G k := by rw [hd]
        _ = _ := by rw [mul_right_comm, hv]
    rw [← mul_pow, ← mul_pow, hh]
  have hc := congrArg (Nat.cast : ℕ → ℤ) hu
  have hW := congrArg (Nat.cast : ℕ → ℤ) hw
  push_cast only [Nat.cast_mul, Nat.cast_pow] at hc hW
  rw [hc, Nat.cast_mul, mul_pow, ← mul_sub, mul_left_comm, sq (sqScale g k : ℤ),
    mul_assoc] at h
  have hz : (sqScale g k : ℤ) ≠ 0 := by
    exact_mod_cast (pow_pos (reducedScale_pos k hg) 2).ne'
  have hf := (mul_dvd_mul_iff_left hz).mp h
  obtain ⟨u,hu'⟩ := hf
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ hz
  push_cast
  linear_combination (sqScale G k : ℤ) * hu' - ((K : ℤ) * t ^ 2 - b) * hW

end Erdos677.Ray
