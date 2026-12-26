module
public import LeanSmallProblems.CHSH.DetectorTensor

/-! # Exact thresholds for independent detector rates -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

/-- The cost of a station at cutoff p with observed click probability r. -/
def need (p r : ℝ) : ℝ := if p < r then (r - p) / ((1 - p) * r) else 0

def factor (p r : ℝ) : ℝ := if p < r then r / p else 1

theorem need_bounds {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : r ≤ 1) :
    0 ≤ need p r ∧ need p r ≤ 1 := by
  unfold need
  split
  · rename_i h
    have ht : 0 < (1 - p) * r := mul_pos (by linarith) (hp.trans h)
    exact ⟨div_nonneg (by linarith) ht.le, (div_le_iff₀ ht).mpr (by nlinarith)⟩
  · simp

theorem factor_bit {p r : ℝ} (hp : 0 < p) (hp' : p < 1) (z : Bool) :
    bit r z = factor p r * (bit (min r p) z - (1 - min r p) * need p r * bit 0 z) := by
  by_cases h : p < r
  · have hr := hp.trans h
    have hp0 := sub_pos.mpr hp'
    rw [min_eq_right h.le, need, factor, ite_eq_left h, ite_eq_left h]
    cases z <;> simp [bit] <;> field_simp; ring
  · simp [min_eq_left (le_of_not_gt h), need, factor, h]

variable {I : Type*} {s : Finset I} {p r : I → ℝ}

/-- Construct a common nonnegative mixture realizing every click pattern. -/
theorem independent_simulation
    (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∑ i ∈ s, need (p i) (r i) ≤ 1) :
    Mix p s (law s r) := by
  let b (i : I) := min (r i) (p i)
  let u (i : I) := need (p i) (r i)
  let c (i : I) := factor (p i) (r i)
  have hb (i) (h : i ∈ s) : 0 ≤ b i ∧ b i ≤ 1 ∧ b i ≤ p i :=
    ⟨le_min (hr i h).1 (hp i h).1.le, (min_le_left _ _).trans (hr i h).2, min_le_right _ _⟩
  have hu (i) (h : i ∈ s) : 0 ≤ u i :=
    (need_bounds (hp i h).1 (hp i h).2 (hr i h).2).1
  have hc (i) (h : i ∈ s) : 0 ≤ c i := by
    dsimp [c, factor]
    split
    · exact div_nonneg (hr i h).1 (hp i h).1.le
    · exact zero_le_one
  have eq : law s r = (∏ i ∈ s, c i) • shifted s b (rebate b u) := by
    rw [law, shifted, ← Finset.prod_smul]
    refine prod_congr rfl fun i hi => ?_
    ext w
    exact factor_bit (hp i hi).1 (hp i hi).2 (w i)
  rw [eq]
  exact .scale _ (prod_nonneg hc) (shifted_mix hb hu hs)

theorem Simple.cost (h : Simple p s r) (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) :
    ∑ i ∈ s, need (p i) (r i) ≤ 1 := by
  by_cases he : ∃ i ∈ s, p i < r i
  · obtain ⟨i, hi, e⟩ := he
    rw [sum_eq_single_of_mem i hi]
    · exact (need_bounds (hp i hi).1 (hp i hi).2 (h.1 i hi).2).2
    · intro j hj hji
      exact ite_eq_right (fun h' => hji (h.2 j hj i hi h' e))
  · push Not at he
    have hz i (hi : i ∈ s) : need (p i) (r i) = 0 := ite_eq_right (not_lt_of_ge (he i hi))
    rw [sum_eq_zero hz]; exact zero_le_one

/-- All-click coefficient minus the weighted single misses. -/
def price [DecidableEq I] (p : I → ℝ) (s : Finset I) (x : (I → Bool) → ℝ) : ℝ :=
  ((s.card : ℝ) - 1) * x (fun _ => true) -
    ∑ i ∈ s, p i / (1 - p i) * x (fun j => if j = i then false else true)

section
variable [DecidableEq I]

theorem single_miss {i : I} (hi : i ∈ s) (r : I → ℝ) :
    law s r (fun j => if j = i then false else true) =
       (1 - r i) * ∏ j ∈ s.erase i, r j := by
  rw [law_apply, ← mul_prod_erase _ _ hi]
  simp only [bit, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem cost_times {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (h : a < b) :
    (1 - need a b) * b = a / (1 - a) * (1 - b) := by
  have hb := ha.trans h
  have h1 := sub_pos.mpr ha'
  rw [need, ite_eq_left h]
  field_simp
  ring

theorem price_off
    (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) (i) (hi : i ∈ s) :
    (1 - need (p i) (r i)) * (∏ j ∈ s, r j) ≤
      p i / (1 - p i) * law s r (fun j => if j = i then false else true) := by
  rw [single_miss hi, ← mul_prod_erase s r hi, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j hj => (hr j (mem_of_mem_erase hj)).1)
  obtain ⟨h1, h2⟩ := hp i hi
  by_cases e : p i < r i
  · exact le_of_eq (cost_times h1 h2 e)
  · have hd := sub_pos.mpr h2
    rw [need, ite_eq_right e, sub_zero, one_mul, div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).mpr (by nlinarith)

theorem price_atom (h : Simple p s r) (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) :
    price p s (law s r) ≤ 0 := by
  have hc := h.cost hp
  have hm : 0 ≤ ∏ j ∈ s, r j := prod_nonneg fun j hj => (h.1 j hj).1
  have ht := sum_le_sum (price_off hp h.1)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at ht
  rw [price, sub_nonpos, law_apply]
  simp only [bit, ↓reduceIte]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) hm).trans ht

theorem Mix.price_le {x} (h : Mix p s x) (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) :
    price p s x ≤ 0 := by
  induction h with
  | zero => simp [price]
  | atom r hr => exact price_atom hr hp
  | @add x y _ _ ih jh =>
    have e : price p s (x + y) = price p s x + price p s y := by
      simp only [price, Pi.add_apply, mul_add, sum_add_distrib]
      ring
    rw [e]; exact add_nonpos ih jh
  | @scale x c hc _ ih =>
    have e : price p s (c • x) = c * price p s x := by
      simp only [price, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j hj => by ring
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hc ih

theorem price_exact (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) (ht : ∀ i ∈ s, p i < r i) :
    price p s (law s r) = ((∑ j ∈ s, need (p j) (r j)) - 1) * ∏ j ∈ s, r j := by
  have e (i) (hi : i ∈ s) :
      p i / (1 - p i) * law s r (fun j => if j = i then false else true) =
        (1 - need (p i) (r i)) * (∏ j ∈ s, r j) := by
    rw [single_miss hi, ← mul_prod_erase s r hi, ← mul_assoc, ← mul_assoc,
      cost_times (hp i hi).1 (hp i hi).2 (ht i hi)]
  rw [price, sum_congr rfl e, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, law_apply]
  simp only [bit, ↓reduceIte]
  ring

end

theorem independent_cost
    (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) (h : Mix p s (law s r)) :
    ∑ i ∈ s, need (p i) (r i) ≤ 1 := by
  classical
  let t := s.filter (fun j => p j < r j)
  have ht : t ⊆ s := filter_subset ..
  have ha (j) (hj : j ∈ t) : p j < r j := (mem_filter.mp hj).2
  have hc (j) (hj : j ∈ t) := hp j (ht hj)
  have hm : 0 < ∏ j ∈ t, r j :=
    prod_pos fun j hj => (hc j hj).1.trans (ha j hj)
  have he := (restrict_law ht h).price_le hc
  rw [price_exact hc ha] at he
  have h0 : (∑ j ∈ t, need (p j) (r j)) = ∑ j ∈ s, need (p j) (r j) := by
    refine sum_subset ht fun j hj h' => ite_eq_right (fun e => h' (mem_filter.mpr ⟨hj, e⟩))
  rw [h0] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left he hm)

/-- Exact heterogeneous classification, including zero efficiencies.
Use 'normalized_iff' to read this as one finite probability distribution. -/
theorem independent_iff (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    Mix p s (law s r) ↔ ∑ i ∈ s, need (p i) (r i) ≤ 1 :=
  ⟨independent_cost hp, independent_simulation hp hr⟩

theorem need_settings {m η : ℝ} (hm : 1 < m) (hη : 0 < η) :
    need (1 / m) η = max 0 ((m * η - 1) / ((m - 1) * η)) := by
  have hm0 : 0 < m := by linarith
  have hm1 := sub_pos.mpr hm
  have hd := mul_pos hm1 hη
  by_cases h : 1 / m < η
  · have ht := (div_lt_iff₀ hm0).mp h
    rw [need, ite_eq_left h, max_eq_right (div_nonneg (by nlinarith) hd.le)]
    have ht' : 0 < 1 - 1 / m := by rw [one_sub_div hm0.ne']; exact div_pos hm1 hm0
    field_simp
  · rw [need, ite_eq_right h, max_eq_left]
    have ht := (le_div_iff₀ hm0).mp (le_of_not_gt h)
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le

/-- Common efficiency at N stations with M settings, including N = 1.
The right hand side is the Massar–Pironio threshold. -/
theorem symmetric_iff (s : Finset I) (hne : s.Nonempty) {M η : ℝ}
    (hM : 1 < M) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Mix (fun _ => 1 / M) s (law s (fun _ => η)) ↔
      η ≤ (s.card : ℝ) / (((s.card : ℝ) - 1) * M + 1) := by
  have hN : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hM0 : 0 < M := by linarith
  have hd : 0 < ((s.card : ℝ) - 1) * M + 1 := by nlinarith
  have hM' : 1/M < 1 := by rw [div_lt_iff₀ hM0]; linarith
  rw [independent_iff (fun _ _ => ⟨one_div_pos.mpr hM0, hM'⟩) (fun _ _ => ⟨h0, h1⟩),
      sum_const, nsmul_eq_mul, le_div_iff₀ hd]
  unfold need
  split
  · rename_i he
    have hη := (one_div_pos.mpr hM0).trans he
    have hp := mul_pos (sub_pos.mpr hM') hη
    rw [← mul_div_assoc, div_le_iff₀ hp]
    field_simp
    constructor <;> intro h <;> linarith
  · rename_i he
    have hf := (le_div_iff₀ hM0).mp (le_of_not_gt he)
    have hz := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hN)
    simp only [mul_zero, zero_le_one, true_iff]
    linarith

end CHSH.Detector
