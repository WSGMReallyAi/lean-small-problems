module

public import LeanSmallProblems.Erdos677.PacketScales

/-!
# 从整阶联合限制到全表平方和

几何输入是对每个平方预算内的非负整数阶数组的单侧估计。
两侧允许不同的逐格上限。见 notes/erdos677-energy.md。
-/

@[expose] public section
namespace Erdos677.JetMass
open Finset

noncomputable section
variable {ι : Type*} (S : Finset ι) (x : ι → ℝ)

def energy := ∑ i ∈ S, x i ^ 2

def part (i : ι) := max (x i) 0

/-- 投入与偏差正部成正比的整数阶数，不需要有理权重假设。 -/
theorem allocate {M s : ℝ} (hm : 0 < M) (hs : 0 < s)
    (he : energy S (part x) = s ^ 2) :
    ∃ e : ι → ℕ, (∑ i ∈ S, (e i : ℝ)^2) ≤ M^2 ∧
      (∀ i ∈ S, (e i : ℝ) * s ≤ M * part x i) ∧
      M * s ≤ (∑ i ∈ S, (e i : ℝ) * x i) + ∑ i ∈ S, part x i := by
  let e (i : ι) := ⌊M * part x i / s⌋₊
  have hp (i : ι) : 0 ≤ part x i := le_max_right _ _
  have hu (i : ι) : (e i : ℝ) * s ≤ M * part x i :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (mul_nonneg hm.le (hp i)) hs.le))
  have hl (i : ι) : M * (part x i)^2 ≤ ((e i : ℝ) * x i + part x i) * s := by
    have ht := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (M * part x i / s))
    by_cases hi : 0 ≤ x i
    · have ha : part x i = x i := max_eq_left hi
      change M * part x i < ((e i : ℝ) + 1) * s at ht
      rw [ha] at ht ⊢
      nlinarith [mul_le_mul_of_nonneg_right ht.le hi]
    · have ha : part x i = 0 := max_eq_right (le_of_not_ge hi)
      simp [e, ha]
  unfold energy at he
  refine ⟨e, ?_, fun i _ ↦ hu i, ?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    rw [Finset.sum_mul, ← he, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [he, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hu i) _
  · apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc, ← sq, ← he, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact sum_le_sum fun i _ ↦ hl i

/-- 对正偏差可省去逐格上限。对负偏差只需在超过目标范数时验证上限。 -/
theorem one_side {M B L : ℝ} (hm : 0 < M) (hl : 0 ≤ L)
    (hb : B + ∑ i ∈ S, part x i ≤ M * L)
    (test : ∀ e : ι → ℕ, (∑ i ∈ S, (e i : ℝ)^2) ≤ M^2 →
      (∀ i ∈ S, (e i : ℝ) * L ≤ M * part x i) →
      ∑ i ∈ S, (e i : ℝ) * x i ≤ B) :
    energy S (part x) ≤ L ^ 2 := by
  by_contra! h
  let s := Real.sqrt (energy S (part x))
  have hs : energy S (part x) = s ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
  have hsl : L < s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg _]
  obtain ⟨e,he,hu,ht⟩ := allocate S x hm (hl.trans_lt hsl) hs
  have hd := test e he fun i hi ↦ le_trans
    (mul_le_mul_of_nonneg_left hsl.le (by positivity : 0 ≤ (e i : ℝ))) (hu i hi)
  exact (mul_lt_mul_of_pos_left hsl hm).not_ge
    (ht.trans ((add_le_add_left hd _).trans hb))

theorem split :
    energy S x = energy S (part x) + energy S (part fun i ↦ -x i) := by
  unfold energy part
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (x i) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

/-- 一次检验整数权重后，允许实权重、负权重及随矩阵而变的权重。 -/
theorem weighted (w : ι → ℝ) {B : ℝ} (h : energy S x ≤ B) :
    (∑ i ∈ S, w i * x i)^2 ≤ energy S w * B :=
  (sum_mul_sq_le_sq_mul_sq S w x).trans
    (mul_le_mul_of_nonneg_left h (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem two_sided {M B L K : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hb : B + ∑ i ∈ S, part x i ≤ M * L)
    (hc : B + ∑ i ∈ S, part (fun i ↦ -x i) i ≤ M * L)
    (hd : ∀ i ∈ S, M * part (fun j ↦ -x j) i ≤ K * L)
    (upper : ∀ e : ι → ℕ, (∑ i ∈ S, (e i : ℝ)^2) ≤ M^2 →
      ∑ i ∈ S, (e i : ℝ) * x i ≤ B)
    (lower : ∀ e : ι → ℕ, (∑ i ∈ S, (e i : ℝ)^2) ≤ M^2 →
      (∀ i ∈ S, (e i : ℝ) ≤ K) → ∑ i ∈ S, (e i : ℝ) * (-x i) ≤ B) :
    energy S x ≤ 2 * L ^ 2 := by
  rw [split, two_mul]
  apply add_le_add (one_side S x hm hl.le hb (fun e he _ ↦ upper e he))
  apply one_side S _ hm hl.le hc
  intro e he hu
  exact lower e he fun i hi ↦ le_of_mul_le_mul_right ((hu i hi).trans (hd i hi)) hl

/-- 在阈值以上的格数，特别可用于所有空格。 -/
theorem exceptional {T : Finset ι} (ht : T ⊆ S) (a : ℝ)
    (hx : ∀ i ∈ T, a ≤ |x i|) (ha : 0 ≤ a) :
    T.card * a^2 ≤ energy S x := by
  calc
    _ = ∑ _i ∈ T, a ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, x i ^ 2 := sum_le_sum fun i hi ↦ by
      simpa using pow_le_pow_left₀ ha (hx i hi) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ sq_nonneg _

def deviation (m n k : ℕ) (z : ℕ × ℕ) : ℝ :=
  Real.log (Packets.packet m n k z) - Real.log m / k

open Packets in
theorem empty_cells {m n k : ℕ} (hm : 1 ≤ m) :
    ((grid k).filter (fun z ↦ packet m n k z = 1)).card * (Real.log m / k) ^ 2 ≤
      energy (grid k) (deviation m n k) := by
  apply exceptional _ _ (filter_subset _ _) _
  · intro z hz
    simp only [deviation, (mem_filter.mp hz).2, Nat.cast_one, Real.log_one, zero_sub, abs_neg]
    exact le_abs_self _
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (by positivity)

end

end Erdos677.JetMass
