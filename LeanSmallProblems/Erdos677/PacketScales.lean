module

public import LeanSmallProblems.Erdos677.Interpolate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős 677 的分层计数与任意格集的对数总量

外部输入是各层的格数上界。计数常数可以统一取在一个大集合上，
结论同时约束它的每个子集。见 notes/erdos677-multiscale.md。
-/

@[expose] public section
namespace Erdos677.Packets
open Finset

noncomputable section
section
variable {ι : Type*} (S : Finset ι) (w : ι → ℝ)

def excess (j : ℕ) := ∑ z ∈ S, max (w z - 1 / (8 : ℝ)^j) 0

theorem excess_step (j : ℕ) : excess S w (j+1) ≤ excess S w j +
    ((S.filter (fun z ↦ 1 / (8 : ℝ) ^ (j + 1) < w z)).card : ℝ) / (8 : ℝ)^j := by
  let p := fun z ↦ 1 / (8 : ℝ) ^ (j + 1) < w z
  have hs : ∑ z ∈ S, (if p z then 1 / (8 : ℝ)^j else 0) =
      ((S.filter p).card : ℝ) / (8 : ℝ)^j := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  unfold excess
  rw [← hs, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases hz : p z
  · rw [ite_eq_left hz, max_eq_left (sub_nonneg.mpr (le_of_lt hz))]
    linarith [le_max_left (w z - 1 / (8 : ℝ)^j) 0, show 0 ≤ 1 / (8 : ℝ) ^ (j + 1) by positivity]
  · rw [ite_eq_right hz, max_eq_right (sub_nonpos.mpr (le_of_not_gt hz)), add_zero]
    exact le_max_right _ _

theorem excess_bound (hw : ∀ z ∈ S, w z ≤ 1) (j : ℕ) (C B : ℝ)
    (hc : ∀ i < j, ((S.filter (fun z ↦ 1 / (8 : ℝ) ^ (i + 1) < w z)).card : ℝ) ≤
      C * 16 ^ (i + 1) + B) :
    excess S w j ≤ 16*C*(2^j-1) + 8/7*B*(1-1/8^j) := by
  induction j with
  | zero =>
    have he : excess S w 0 = 0 := by
      apply sum_eq_zero
      intro z hz
      simp only [pow_zero, div_one, max_eq_right (sub_nonpos.mpr (hw z hz))]
    rw [he]
    norm_num
  | succ j ih =>
    refine (excess_step S w j).trans ?_
    refine (add_le_add (ih (fun i hi ↦ hc i (by omega)))
      (div_le_div_of_nonneg_right (hc j (by omega)) (by positivity : 0 ≤ (8 : ℝ)^j))).trans ?_
    have he : (16 : ℝ) ^ (j + 1) = 16*(2^j*8^j) := by
      rw [pow_succ, ← mul_pow]
      norm_num [mul_comm]
    rw [he, pow_succ, pow_succ (8 : ℝ) j]
    apply le_of_eq
    field_simp
    ring

theorem sum_from_counts {T : Finset ι} (hs : S ⊆ T) (hw : ∀ z ∈ S, w z ≤ 1)
    (j : ℕ) (C B : ℝ)
    (hc : ∀ i < j, ((T.filter (fun z ↦ 1 / (8 : ℝ) ^ (i + 1) < w z)).card : ℝ) ≤
      C * 16 ^ (i + 1) + B) :
    ∑ z ∈ S, w z ≤ S.card / (8 : ℝ)^j + (16*C*(2^j-1) + 8/7*B*(1-1/8^j)) := by
  have h := excess_bound S w hw j C B (fun i hi ↦ le_trans
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (hc i hi))
  refine le_trans ?_ (add_le_add (le_refl _) h)
  have he : ∑ _z ∈ S, (1 / (8 : ℝ)^j) = S.card / (8 : ℝ)^j := by
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  unfold excess
  rw [← he, ← sum_add_distrib]
  exact sum_le_sum fun z _ ↦ by linarith [le_max_left (w z - 1 / (8 : ℝ)^j) 0]

end

def logPacket (m n k : ℕ) (z : ℕ × ℕ) :=
  Real.log (packet m n k z) / Real.log m

theorem logPacket_le_one {m n k : ℕ} (hm : 1 < m) (hn : n + k ≤ m)
    {z : ℕ × ℕ} (hz : z ∈ grid k) : logPacket m n k z ≤ 1 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_product.mp hz).2
  have hd := (packet_dvd m n k z).trans (Nat.gcd_dvd_right _ _)
  have hp := packet_pos m n k hz
  have hu' := Nat.le_of_dvd (by omega : 0 < n + z.2) hd
  apply div_le_one_of_le₀
  · exact Real.log_le_log (by positivity) (by exact_mod_cast hu'.trans (by omega : n + z.2 ≤ m))
  · exact Real.log_nonneg (by exact_mod_cast hm.le)

theorem threshold_iff {m n k : ℕ} (hm : 1 < m) {z : ℕ × ℕ} (hz : z ∈ grid k)
    (t : ℕ) (ht : 0 < t) :
    1 / (t : ℝ) < logPacket m n k z ↔ m < (packet m n k z)^t := by
  have hp := packet_pos m n k hz
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have h : ((m : ℝ) < (packet m n k z : ℝ)^t) ↔ m < (packet m n k z)^t := by
    norm_cast
  unfold logPacket
  rw [div_lt_div_iff₀ (by positivity) (Real.log_pos hm'), one_mul, mul_comm _ (t : ℝ),
    ← Real.log_pow, Real.log_lt_log_iff (by linarith) (by positivity), h]

theorem scales {m n k : ℕ} (hm : 1 < m) (hn : n + k ≤ m)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) (j : ℕ) (C B : ℝ)
    (hc : ∀ i < j, ((heavy m n k k (8 ^ (i + 1))).card : ℝ) ≤ C * 16 ^ (i + 1) + B) :
    ∑ z ∈ S, logPacket m n k z ≤
      S.card / (8 : ℝ)^j + (16*C*(2^j-1) + 8/7*B*(1-1/8^j)) := by
  refine sum_from_counts S _ hs (fun z hz ↦ logPacket_le_one hm hn (hs hz)) j C B ?_
  intro i hi
  apply le_trans _ (hc i hi)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, (threshold_iff hm hz _ (by positivity)).mp (by push_cast; exact h)⟩

open scoped Nat in
theorem log_mass {m n k : ℕ} (hm : 1 < m) (hk : 0 < k)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    (k : ℝ) - Real.log (((k-1)! * Nat.lcmUpto k : ℕ) : ℝ) / Real.log m ≤
      ∑ z ∈ grid k, logPacket m n k z := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 := Real.log_pos hm'
  have hp (z : ℕ × ℕ) (hz : z ∈ grid k) : 0 < (packet m n k z : ℝ) := by
    exact_mod_cast packet_pos m n k hz
  have hf := Nat.factorial_pos (k-1)
  have hl := Nat.lcmUpto_pos k
  have h := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans (mass k hk hd)
  have hr : (m : ℝ)^k ≤ (((k-1)! * Nat.lcmUpto k : ℕ) : ℝ) *
      ∏ z ∈ grid k, (packet m n k z : ℝ) := by exact_mod_cast h
  have ht := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_mul (by positivity) (prod_pos hp).ne',
    Real.log_prod (fun z hz ↦ (hp z hz).ne')] at ht
  unfold logPacket
  rw [← sum_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm0]
  linarith

open scoped Nat in
/-- 未删格中留下的总量。被删格可以从整表的实际值中自适应选出。 -/
theorem remaining {m n k : ℕ} (hm : 1 < m) (hn : n + k ≤ m) (hk : 0 < k)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) (j : ℕ) (C B : ℝ)
    (hc : ∀ i < j, ((heavy m n k k (8 ^ (i + 1))).card : ℝ) ≤ C * 16 ^ (i + 1) + B) :
    (k : ℝ) - Real.log (((k-1)! * Nat.lcmUpto k : ℕ) : ℝ) / Real.log m -
      (S.card / (8 : ℝ)^j + (16*C*(2^j-1) + 8/7*B*(1-1/8^j))) ≤
      ∑ z ∈ grid k \ S, logPacket m n k z := by
  have h := log_mass hm hk hd
  rw [← sum_sdiff hs] at h
  linarith [scales hm hn hs j C B hc]

/-- 同一正整数若承载所有未删格，则其对数不得小于剩余格的总量。 -/
theorem joint_log_bound {m n k b : ℕ} (hm : 1 < m) (hb : 0 < b)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hd : ∀ z ∈ S, packet m n k z ∣ b) :
    ∑ z ∈ S, logPacket m n k z ≤ Real.log b / Real.log m := by
  have he := Nat.le_of_dvd hb (product_dvd (le_refl k) hs hd)
  have hp (z : ℕ × ℕ) (hz : z ∈ S) : 0 < (packet m n k z : ℝ) := by
    exact_mod_cast packet_pos m n k (hs hz)
  have h := Real.log_le_log (prod_pos hp) (by exact_mod_cast he :
    ∏ z ∈ S, (packet m n k z : ℝ) ≤ (b : ℝ))
  rw [Real.log_prod (fun z hz ↦ (hp z hz).ne')] at h
  unfold logPacket
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by exact_mod_cast hm.le))

end

end Erdos677.Packets
