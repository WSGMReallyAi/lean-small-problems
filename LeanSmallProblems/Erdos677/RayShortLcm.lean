module

public import LeanSmallProblems.Erdos677.RayPairAuto

/-!
# 偏移最高层和次高层

正偏移中每个素数的次高指数恰好在一个短得多的同奇偶偏移表上取到。
用这一张表刻画全部两两乘积的公因子，不需逐个素数构造。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {k D i j t : ℕ}

def shortLength (k : ℕ) :=
  if k % 2 = 0 then 2 * ((k + 2) / 6) else 2 * (k / 4) + 1

def shortLcm (k : ℕ) := offsetLcm (shortLength k)

def peakPart (k : ℕ) := offsetLcm k / shortLcm k

private theorem offset_at (ht : 0 < t) (hlt : t < k) (he : t % 2 = (k + 1) % 2) :
    ∃ i ∈ Ioc 0 (k / 2), k + 1 - 2 * i = t :=
  ⟨(k + 1 - t) / 2,mem_Ioc.mpr (by omega),by omega⟩

private theorem offset_eq (hi : i ∈ Ioc 0 (k / 2)) :
    (k + 1 - 2 * i) * offsetQuot k i = offsetLcm k :=
  Nat.mul_div_cancel' (dvd_lcm (f := fun j ↦ k + 1 - 2 * j) hi)

private theorem short_dvd {W : ℕ} (h : ∀ t : ℕ, 0 < t → t % 2 = (k + 1) % 2 →
    (if k % 2 = 0 then 3 * t else 2 * t) < k → t ∣ W) : shortLcm k ∣ W := by
  unfold shortLcm offsetLcm
  apply Finset.lcm_dvd
  intro i hi
  apply h <;> simp only [mem_Ioc,shortLength] at * <;> split_ifs at * <;> omega

theorem shortLcm_dvd (k : ℕ) : shortLcm k ∣ offsetLcm k := by
  apply short_dvd
  intro t ht he hl
  obtain ⟨i,hi,hi'⟩ := offset_at ht (show t < k by split_ifs at hl <;> omega) he
  rw [← hi', ← offset_eq hi]
  exact dvd_mul_right _ _

theorem short_mul_peak (k : ℕ) : shortLcm k * peakPart k = offsetLcm k :=
  Nat.mul_div_cancel' (shortLcm_dvd k)

/-- 每个短偏移都有另一个偏移是它的倍数。 -/
theorem pairFactor.dvd_peak (hk : 4 ≤ k) (h : pairFactor k D) : D ∣ peakPart k := by
  have hd := h.dvd_offsetLcm hk
  rw [peakPart, Nat.dvd_div_iff_mul_dvd (shortLcm_dvd _), mul_comm,
    ← Nat.dvd_div_iff_mul_dvd hd]
  apply short_dvd
  intro t ht he hl
  let z := if k % 2 = 0 then 3 * t else 2 * t
  have hz : t < z := by unfold z; split <;> omega
  have hz' : z < k := hl
  have hze : z % 2 = (k + 1) % 2 := by unfold z; split <;> omega
  have htz : t ∣ z := by unfold z; split <;> exact dvd_mul_left _ _
  obtain ⟨i,hi,hi'⟩ := offset_at ht (hz.trans hz') he
  obtain ⟨j,hj,hj'⟩ := offset_at (ht.trans hz) hz' hze
  have he₁ := offset_eq hi
  have he₂ := offset_eq hj
  rw [hi'] at he₁
  rw [hj'] at he₂
  have hc : offsetQuot k j ∣ offsetQuot k i := by
    apply Nat.dvd_of_mul_dvd_mul_left ht
    rw [he₁,← he₂]
    exact mul_dvd_mul htz (dvd_refl _)
  have hD : D ∣ offsetQuot k i := by
    apply h.1.isRadical 2
    rw [sq]
    exact (h.2 i hi j hj (by rintro rfl; omega)).trans (mul_dvd_mul_left _ hc)
  rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm, ← he₁]
  exact mul_dvd_mul_left _ hD

private theorem few_multiples {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hda : d ∣ a) (hdb : d ∣ b) (hne : a ≠ b)
    (hla : a < k) (hlb : b < k)
    (hea : a % 2 = (k + 1) % 2) (heb : b % 2 = (k + 1) % 2) :
    (if k % 2 = 0 then 3 * d else 2 * d) < k := by
  have hd := Nat.pos_of_dvd_of_pos hda ha
  have mul (x : ℕ) (hx : 0 < x) (h : d ∣ x) (he : x % 2 = (k + 1) % 2)
      (hl : x < k) (hu : k ≤ if k % 2 = 0 then 3 * d else 2 * d) : x = d := by
    obtain ⟨j,rfl⟩ := h
    have hj : j < 3 := by
      by_contra! hn
      have := Nat.mul_le_mul_left d hn
      split_ifs at hu <;> omega
    have hj' : 0 < j := Nat.pos_of_mul_pos_left hx
    have hj₁ : j = 1 ∨ j = 2 := by omega
    rcases hj₁ with rfl | rfl
    · exact mul_one _
    · split_ifs at hu <;> omega
  by_contra! h
  exact hne ((mul a ha hda hea hla h).trans (mul b hb hdb heb hlb h).symm)

/-- 任意两个不同偏移的最大公因数，本身就在短表内。 -/
theorem gcd_dvd_short (hi : i ∈ Ioc 0 (k / 2)) (hj : j ∈ Ioc 0 (k / 2)) (hij : i ≠ j) :
    (k + 1 - 2 * i).gcd (k + 1 - 2 * j) ∣ shortLcm k := by
  rw [mem_Ioc] at hi hj
  let a := k + 1 - 2 * i
  let b := k + 1 - 2 * j
  let d := a.gcd b
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b := Nat.gcd_dvd_right _ _
  have hh := few_multiples (k := k) ha hb hda hdb (by unfold a b; omega)
    (by unfold a; omega) (by unfold b; omega) (by unfold a; omega) (by unfold b; omega)
  have he : d % 2 = (k + 1) % 2 := by
    by_cases hk : k % 2 = 0
    · have : ¬ 2 ∣ d := fun h ↦ (show ¬ 2 ∣ a by unfold a; omega) (h.trans hda)
      omega
    · have : 2 ∣ d := Nat.dvd_gcd (by unfold a; omega) (by unfold b; omega)
      omega
  obtain ⟨v,hv,hdv⟩ := offset_at (k := shortLength k) hd
    (by unfold shortLength; split_ifs at * <;> omega)
    (by unfold shortLength; split <;> omega)
  change d ∣ offsetLcm (shortLength k)
  rw [← hdv, ← offset_eq hv]
  exact dvd_mul_right _ _

/-- 次高层精确控制全部两两乘积。 -/
theorem pairFactor_iff_peak (hk : 4 ≤ k) : pairFactor k D ↔ D ∣ peakPart k := by
  refine ⟨pairFactor.dvd_peak hk,fun h ↦ (pairFactor_iff hk).mpr ?_⟩
  intro i hi j hj hij
  let a := k + 1 - 2 * i
  let b := k + 1 - 2 * j
  have ha : 0 < a := by rw [mem_Ioc] at hi; unfold a; omega
  have hb : 0 < b := by rw [mem_Ioc] at hj; unfold b; omega
  have he₁ : a * offsetQuot k i = offsetLcm k := offset_eq hi
  have he₂ : b * offsetQuot k j = offsetLcm k := offset_eq hj
  have hd : a.gcd b * D ∣ offsetLcm k :=
    (mul_dvd_mul (gcd_dvd_short hi hj hij) h).trans (short_mul_peak k).dvd
  have hl : a.lcm b ∣ offsetLcm k :=
    Nat.lcm_dvd ((dvd_mul_right _ _).trans he₁.dvd) ((dvd_mul_right _ _).trans he₂.dvd)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos ha hb)
  rw [mul_mul_mul_comm a b,he₁,he₂,← Nat.gcd_mul_lcm a b, mul_right_comm]
  exact mul_dvd_mul hd hl

theorem peak_pairFactor (hk : 4 ≤ k) : pairFactor k (peakPart k) :=
  (pairFactor_iff_peak hk).mpr (dvd_refl _)

end Erdos677.Ray
