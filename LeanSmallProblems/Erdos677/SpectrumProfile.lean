module

public import LeanSmallProblems.Erdos677.RepeatBase

/-!
# 所有子集的乘积损耗等价于两两最大公因数

支集有限，元素为正，不要求指标值互异。用已知的重复层分解，
从二元数据重建所有子集上的损耗。
-/

@[expose] public section
namespace Erdos677.SpectrumProfile
open Finset RepeatBase

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {f u : ι → ℕ}

def equalPairs (S : Finset ι) (f u : ι → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).gcd (f j) = (u i).gcd (u j)

def defect (S : Finset ι) (f : ι → ℕ) := (∏ i ∈ S, f i) / S.lcm f

theorem common (he : equalPairs S f u) : R S f = R S u := by
  apply Nat.dvd_antisymm
  · rw [R_dvd_iff]
    exact fun i hi j hj h => (he i hi j hj h).dvd.trans
      ((R_dvd_iff S u).mp dvd_rfl i hi j hj h)
  · rw [R_dvd_iff]
    exact fun i hi j hj h => (he i hi j hj h).symm.dvd.trans
      ((R_dvd_iff S f).mp dvd_rfl i hi j hj h)

theorem shared (hf : ∀ i ∈ S, 0 < f i) (he : equalPairs S f u) {i} (hi : i ∈ S) :
    (f i).gcd (R S f) ∣ (u i).gcd (R S u) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rcases Nat.eq_zero_or_pos e with h|h
  · simp [h]
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hd
  refine Nat.dvd_gcd ?_ (h₂.trans (common he).dvd)
  obtain ⟨j,hj,k,hk,hne,hj',hk'⟩ := (R_iff S f hf hp h).mp h₂
  by_cases hij : i = j
  · have h₃ := he i hi k hk (by exact hij ▸ hne)
    exact (Nat.dvd_gcd h₁ hk').trans (h₃.dvd.trans (Nat.gcd_dvd_left _ _))
  · exact (Nat.dvd_gcd h₁ hj').trans
      ((he i hi j hj hij).dvd.trans (Nat.gcd_dvd_left _ _))

omit [DecidableEq ι] in
theorem recover (hf : ∀ i ∈ S, 0 < f i) :
    S.lcm f * defect S f = ∏ i ∈ S, f i := by
  classical
  apply Nat.mul_div_cancel'
  exact ⟨_,(RepeatBase.loss S f hf).symm⟩

omit [DecidableEq ι] in
theorem same (hf : ∀ i ∈ S, 0 < f i) (hu : ∀ i ∈ S, 0 < u i)
    (he : equalPairs S f u) : defect S f = defect S u := by
  classical
  have ht : equalPairs S u f := fun i hi j hj h => (he i hi j hj h).symm
  have hp : (∏ i ∈ S, (f i).gcd (R S f)) = ∏ i ∈ S, (u i).gcd (R S u) :=
    prod_congr rfl fun _ hi => Nat.dvd_antisymm (shared hf he hi) (shared hu ht hi)
  have h₁ : 0 < S.lcm f :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => (hf i hi).ne')
  have h₂ : 0 < S.lcm u :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi => (hu i hi).ne')
  rw [defect,defect,← RepeatBase.loss S f hf,← RepeatBase.loss S u hu,
    Nat.mul_div_cancel_left _ h₁,Nat.mul_div_cancel_left _ h₂,hp,common he]

theorem two (hf : ∀ i ∈ S, 0 < f i) {i j} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    defect {i,j} f = (f i).gcd (f j) := by
  have h₀ : 0 < (f i).lcm (f j) := Nat.lcm_pos (hf i hi) (hf j hj)
  simp only [defect,prod_insert (show i ∉ ({j} : Finset ι) by simp [h]),prod_singleton,
    Finset.lcm_insert,Finset.lcm_singleton,normalize_eq]
  change (f i * f j) / (f i).lcm (f j) = _
  rw [← Nat.gcd_mul_lcm,Nat.mul_div_cancel _ h₀]

omit [DecidableEq ι] in
theorem profile (hf : ∀ i ∈ S, 0 < f i) (hu : ∀ i ∈ S, 0 < u i) :
    equalPairs S f u ↔ ∀ T ⊆ S, defect T f = defect T u := by
  classical
  constructor
  · intro he T ht
    exact same (fun i hi => hf i (ht hi)) (fun i hi => hu i (ht hi))
      (fun i hi j hj h => he i (ht hi) j (ht hj) h)
  · intro h i hi j hj hn
    rw [← two hf hi hj hn,← two hu hi hj hn]
    exact h _ (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))

end Erdos677.SpectrumProfile
