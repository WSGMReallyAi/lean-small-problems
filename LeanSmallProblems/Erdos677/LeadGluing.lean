module

public import LeanSmallProblems.Erdos677.JetFirst
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# 局部首项的同时实现

局部展开可以是任意整系数形式分支。要求辅助式属于同一理想，
例如必须经过一个或多个实际点。以节点分离式的有限幂合并见证。
-/

@[expose] public section
namespace Erdos677.LeadGluing
open PowerSeries Finset

variable {A R ι : Type*} [CommRing A] [CommRing R]

def reads (p : PowerSeries R) (r : ℕ) (a : R) : Prop :=
  X ^ r ∣ p ∧ coeff r p = a

lemma preserve {p q : PowerSeries R} {r : ℕ} {a : R} (hp : reads p r a)
    (hq : constantCoeff q = 1) : reads (q * p) r a := by
  obtain ⟨⟨b,rfl⟩,ha⟩ := hp
  have he (b : PowerSeries R) : coeff r (X ^ r * b) = constantCoeff b := by
    simpa using coeff_X_pow_mul b r 0
  rw [mul_left_comm]
  exact ⟨dvd_mul_right _ _,by rw [he,map_mul,hq,one_mul,← he,ha]⟩

lemma kill {q : PowerSeries R} (hq : constantCoeff q = 0) (p : PowerSeries R)
    {r d : ℕ} (hr : r < d) : reads (q ^ d * p) r 0 := by
  have hf : X ^ d ∣ q ^ d * p := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) d) _
  exact ⟨(pow_dvd_pow _ hr.le).trans hf,X_pow_dvd_iff.mp hf r hr⟩

theorem glue {s : Finset ι} (J : Ideal A) (f : ι → A →+* PowerSeries R)
    (H G : ι → A) (r : ι → ℕ) (a : ι → R) {d : ℕ}
    (hd : ∀ i ∈ s, r i < d) (hG : ∀ i ∈ s, G i ∈ J)
    (h₁ : ∀ i ∈ s, constantCoeff (f i (H i)) = 1)
    (h₀ : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → constantCoeff (f i (H j)) = 0)
    (hr : ∀ i ∈ s, reads (f i (G i)) (r i) (a i)) :
    (∑ j ∈ s, H j ^ d * G j) ∈ J ∧
      ∀ i ∈ s, reads (f i (∑ j ∈ s, H j ^ d * G j)) (r i) (a i) := by
  refine ⟨J.sum_mem (fun j hj => J.mul_mem_left _ (hG j hj)),?_⟩
  intro i hi
  have hp : reads (f i (H i ^ d * G i)) (r i) (a i) := by
    rw [map_mul,map_pow]
    exact preserve (hr i hi) (by rw [map_pow,h₁ i hi,one_pow])
  have hz (j : ι) (hj : j ∈ s) (he : j ≠ i) : reads (f i (H j ^ d * G j)) (r i) 0 := by
    rw [map_mul,map_pow]
    exact kill (h₀ i hi j hj he) _ (hd i hi)
  rw [map_sum]
  constructor
  · apply dvd_sum
    intro j hj
    by_cases he : j = i
    · subst j; exact hp.1
    exact (hz j hj he).1
  rw [map_sum, sum_eq_single_of_mem i hi (fun j hj he => (hz j hj he).2)]
  exact hp.2

/-- 存在分离式时，同一个辅助式能否实现所有首项可逐格判定。 -/
theorem joint {s : Finset ι} (J : Ideal A) (f : ι → A →+* PowerSeries R)
    (H : ι → A) (r : ι → ℕ) (a : ι → R)
    (h₁ : ∀ i ∈ s, constantCoeff (f i (H i)) = 1)
    (h₀ : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → constantCoeff (f i (H j)) = 0) :
    (∃ G ∈ J, ∀ i ∈ s, reads (f i G) (r i) (a i)) ↔
      ∀ i ∈ s, ∃ G ∈ J, reads (f i G) (r i) (a i) := by
  refine ⟨fun ⟨G,hG,hr⟩ i hi => ⟨G,hG,hr i hi⟩,?_⟩
  intro h
  choose! G hG hr using h
  exact ⟨_,glue J f H G r a (d := s.sup r + 1)
    (fun i hi => Nat.lt_succ_of_le (le_sup hi)) hG h₁ h₀ hr⟩

end Erdos677.LeadGluing
