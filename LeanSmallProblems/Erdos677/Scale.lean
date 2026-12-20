module

public import LeanSmallProblems.Erdos677.Leading

/-!
# 排除整族共同放大的矩阵

每格可以有独立的正整数斜率和非负截距。只要求放大参数相同。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Period Signal Readout
variable {m n k t : ℕ}

lemma expansion (s : Finset ℕ) (d e : ℕ → ℕ) (t : ℕ) :
    (t + 1) * (∏ i ∈ s, ((t + 1) * d i + e i)) ≤
      (t + 1) ^ s.card * (t * (∏ i ∈ s, d i) + ∏ i ∈ s, (d i + e i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [prod_insert ha,card_insert_of_notMem ha,pow_succ]
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [mul_left_comm,mul_assoc ((t + 1) ^ s.card)]
    apply Nat.mul_le_mul_left
    have h : (∏ i ∈ s, d i) ≤ ∏ i ∈ s, (d i + e i) :=
      prod_le_prod fun _ _ ↦ Nat.le_add_right _ _
    nlinarith only [Nat.mul_le_mul_left (t * e a) h]

def remainder (k : ℕ) (d e : ℕ → ℕ) :=
  (∏ i ∈ Ioc 0 k, (d i + e i)) - ∏ i ∈ Ioc 0 k, d i

theorem tighter_line {d e f : ℕ → ℕ} (hk : 0 < k) (ht : 0 < t)
    (hd : ∀ i ∈ Ioc 0 k, 0 < d i) (hf : ∀ i ∈ Ioc 0 k, f i = t * d i + e i)
    (hb : Nat.lcmUpto k * remainder k d e + k ≤ t) :
    0 < (∏ i ∈ Ioc 0 k, d i) ∧
      close k (t ^ k) (∏ i ∈ Ioc 0 k, d i) (∏ i ∈ Ioc 0 k, f i) := by
  let D := ∏ i ∈ Ioc 0 k, d i
  let E := ∏ i ∈ Ioc 0 k, (d i + e i)
  let R := ∏ i ∈ Ioc 0 k, f i
  have hp : 0 < D := prod_pos hd
  have hr : t ^ k * D ≤ R := by
    have hh : (∏ i ∈ Ioc 0 k, t * d i) ≤ R :=
      prod_le_prod fun i hi ↦ (Nat.le_add_right _ _).trans_eq (hf i hi).symm
    simpa only [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero] using hh
  refine ⟨hp,hr,?_⟩
  have h₁ : t * R ≤ t ^ k * ((t - 1) * D + E) := by
    have he := expansion (Ioc 0 k) d e (t - 1)
    rw [Nat.sub_add_cancel ht,Nat.card_Ioc,Nat.sub_zero,← prod_congr rfl hf] at he
    exact he
  let L := Nat.lcmUpto k
  have h₂ : t * (R - t ^ k * D) + t ^ k * D ≤ t ^ k * E := by
    rw [Nat.mul_sub_left_distrib]
    have hv := Nat.mul_le_mul_left t hr
    have hh : (t - 1) * D + D = t * D := by rw [← Nat.succ_mul,show (t - 1).succ = t by omega]
    have hw := congrArg (t ^ k * ·) hh
    rw [mul_add] at h₁ hw
    rw [mul_left_comm t] at hv
    rw [mul_left_comm t]
    omega
  have hz : t ≤ t ^ k := by simpa using Nat.pow_le_pow_right ht hk
  have h₃ : t * (R - t ^ k * D) ≤ t ^ k * (E - D) := by
    rw [Nat.mul_sub_left_distrib (t ^ k) E D]
    omega
  change L * (R - t ^ k * D) + k ≤ t ^ k
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_left_comm t L]
  apply (Nat.add_le_add (Nat.mul_le_mul_left L h₃) (Nat.mul_le_mul_right k hz)).trans
  rw [mul_left_comm,← mul_add,mul_comm t]
  exact Nat.mul_le_mul_left _ hb

theorem scaled_line {d e f : ℕ → ℕ} (hk : 0 < k) (ht : 0 < t)
    (hd : ∀ i ∈ Ioc 0 k, 0 < d i) (hf : ∀ i ∈ Ioc 0 k, f i = t * d i + e i)
    (hb : Nat.lcmUpto k * (∏ i ∈ Ioc 0 k, (d i + e i)) ≤ t) :
    0 < (∏ i ∈ Ioc 0 k, d i) ∧
      close k (t ^ k) (∏ i ∈ Ioc 0 k, d i) (∏ i ∈ Ioc 0 k, f i) := by
  let L := Nat.lcmUpto k
  have h₃ : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos k) (by
    unfold L
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval (by omega) (by omega))
  have hl := Nat.mul_le_mul_left L (show 1 ≤ ∏ i ∈ Ioc 0 k, d i from prod_pos hd)
  rw [mul_one] at hl
  apply tighter_line hk ht hd hf
  unfold remainder
  rw [Nat.mul_sub_left_distrib]
  have hb₁ := Nat.mul_le_mul_left L (show (∏ i ∈ Ioc 0 k, d i) ≤ ∏ i ∈ Ioc 0 k,
    (d i + e i) from prod_le_prod fun _ _ ↦ Nat.le_add_right _ _)
  unfold L at *
  omega

/-- 只计低于最高次的系数。截距全为一时，门槛关于斜率的次数降一。 -/
theorem tighter {d e : ℕ → ℕ → ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (ht : 0 < t)
    (h : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
      0 < d i j ∧ packet m n k (i, j) = t * d i j + e i j)
    (h₁ : ∀ i ∈ Ioc 0 k, Nat.lcmUpto k * remainder k (d i) (e i) + k ≤ t)
    (h₂ : ∀ j ∈ Ioc 0 k, Nat.lcmUpto k *
      remainder k (fun i ↦ d i j) (fun i ↦ e i j) + k ≤ t) : lcmInterval m k ≠ lcmInterval n k := by
  apply leading (Z := t ^ k) (r := fun i ↦ ∏ j ∈ Ioc 0 k, d i j)
    (s := fun j ↦ ∏ i ∈ Ioc 0 k, d i j) hk hm prod_comm
  · exact fun i hi ↦ tighter_line (d := d i) (e := e i) hk ht
      (fun j hj ↦ (h i hi j hj).1) (fun j hj ↦ (h i hi j hj).2) (h₁ i hi)
  · exact fun j hj ↦ tighter_line (d := fun i ↦ d i j) (e := fun i ↦ e i j) hk ht
      (fun i hi ↦ (h i hi j hj).1) (fun i hi ↦ (h i hi j hj).2) (h₂ j hj)

def expands (m n k t : ℕ) (d e : ℕ → ℕ → ℕ) :=
  0 < t ∧
  (∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
    0 < d i j ∧ packet m n k (i, j) = t * d i j + e i j) ∧
  (∀ i ∈ Ioc 0 k, Nat.lcmUpto k * (∏ j ∈ Ioc 0 k, (d i j + e i j)) ≤ t) ∧
  (∀ j ∈ Ioc 0 k, Nat.lcmUpto k * (∏ i ∈ Ioc 0 k, (d i j + e i j)) ≤ t)

theorem scale_exclude {d e : ℕ → ℕ → ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (hu : expands m n k t d e) : lcmInterval m k ≠ lcmInterval n k := by
  obtain ⟨ht,h,h₁,h₂⟩ := hu
  apply leading (Z := t ^ k) (r := fun i ↦ ∏ j ∈ Ioc 0 k, d i j)
    (s := fun j ↦ ∏ i ∈ Ioc 0 k, d i j) hk hm prod_comm
  · exact fun i hi ↦ scaled_line (d := d i) (e := e i) hk ht
      (fun j hj ↦ (h i hi j hj).1) (fun j hj ↦ (h i hi j hj).2) (h₁ i hi)
  · exact fun j hj ↦ scaled_line (d := fun i ↦ d i j) (e := fun i ↦ e i j) hk ht
      (fun i hi ↦ (h i hi j hj).1) (fun i hi ↦ (h i hi j hj).2) (h₂ j hj)

/-- 在放大族上，部分格子通过已经强迫严格高度障碍。 -/
theorem scale_strict {d e : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    (hk : 0 < k) (hm : n + k ≤ m) (hu : expands m n k t d e)
    (hs : S ⊆ grid k) (hc : 32 ^ k ≤ t ^ S.card)
    (ha : coef n m k < coef m n k) (hf : fits m n k S (coef n m k) (coef m n k)) :
    limit k (Signal.total m n k) < (m + 1) ^ k := by
  have ht : ∀ z ∈ S, t ≤ packet m n k z := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp (hs hz)
    obtain ⟨hv,he⟩ := hu.2.1 i hi j hj
    rw [he]
    exact (Nat.le_mul_of_pos_right t hv).trans (Nat.le_add_right _ _)
  exact lt_of_not_ge fun hl ↦ scale_exclude hk hm hu
    ((region_iff hs hk hm (dense hk hm hc ht)).mpr ⟨ha,hf,hl⟩)

end Erdos677.Height
