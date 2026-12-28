module

public import LeanSmallProblems.Erdos677.SpectrumProfile

/-!
# 平移时保持全部子集损耗的精确判据

对一般的有限正整数族，前后两组的重复层都必须整除平移量。
-/

@[expose] public section
namespace Erdos677.SpectrumTranslate
open Finset RepeatBase SpectrumProfile

variable {ι : Type*} {S : Finset ι} {f u w : ι → ℕ} {d : ℕ}

theorem translate [DecidableEq ι] (h : ∀ i ∈ S, u i = f i + d) :
    equalPairs S f u ↔ R S f ∣ d ∧ R S u ∣ d := by
  constructor
  · intro he
    rw [← common he,and_self,R_dvd_iff]
    intro i hi j hj hn
    have hu : (f i).gcd (f j) ∣ f i + d := by
      rw [← h i hi,he i hi j hj hn]
      exact Nat.gcd_dvd_left _ _
    simpa using Nat.dvd_sub hu (Nat.gcd_dvd_left (f i) (f j))
  · rintro ⟨hf,hu⟩ i hi j hj hn
    have h₁ := (R_dvd_iff S f).mp hf i hi j hj hn
    have h₂ := (R_dvd_iff S u).mp hu i hi j hj hn
    apply Nat.dvd_antisymm
    · rw [h i hi,h j hj]
      exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left _ _) h₁)
        (dvd_add (Nat.gcd_dvd_right _ _) h₁)
    · rw [h i hi,h j hj] at h₂ ⊢
      exact Nat.dvd_gcd ((Nat.dvd_add_left h₂).mp (Nat.gcd_dvd_left _ _))
        ((Nat.dvd_add_left h₂).mp (Nat.gcd_dvd_right _ _))

theorem criterion [DecidableEq ι] (hf : ∀ i ∈ S, 0 < f i)
    (h : ∀ i ∈ S, u i = f i + d) :
    (∀ T ⊆ S, defect T f = defect T u) ↔ (R S f).lcm (R S u) ∣ d := by
  have hu : ∀ i ∈ S, 0 < u i := fun i hi => by rw [h i hi]; exact Nat.add_pos_left (hf i hi) _
  rw [← profile hf hu,translate h,Nat.lcm_dvd_iff]

theorem scaled (hf : ∀ i ∈ S, 0 < f i) (hu : ∀ i ∈ S, 0 < u i)
    (he : equalPairs S f u) (hm : ∀ i ∈ S, u i = f i * w i) :
    S.lcm u = S.lcm f * ∏ i ∈ S, w i := by
  have hp : 0 < ∏ i ∈ S, f i := prod_pos hf
  rw [← recover hf] at hp
  have hd : 0 < defect S f := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  apply Nat.eq_of_mul_eq_mul_right hd
  rw [mul_right_comm (S.lcm f),recover hf,same hf hu he,recover hu,← prod_mul_distrib]
  exact prod_congr rfl hm

theorem copy (h : ∀ i ∈ S, u i = f i + d)
    (period : ∀ i ∈ S, ∀ j ∈ S, f i < f j → f j - f i ∣ d)
    (inj : Set.InjOn f ↑S) : equalPairs S f u := by
  classical
  have both : ∀ i ∈ S, ∀ j ∈ S, f i < f j →
      (f i).gcd (f j) ∣ d ∧ (u i).gcd (u j) ∣ d := by
    intro i hi j hj hij
    have ht := period i hi j hj hij
    refine ⟨(Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)).trans ht,?_⟩
    have hd : (u i).gcd (u j) ∣ u j - u i :=
      Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rw [h i hi,h j hj,Nat.add_sub_add_right] at hd
    rw [h i hi,h j hj]
    exact hd.trans ht
  have all : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (f i).gcd (f j) ∣ d ∧ (u i).gcd (u j) ∣ d := by
    intro i hi j hj hn
    rcases lt_or_gt_of_ne (inj.ne hi hj hn) with h₁|h₁
    · exact both i hi j hj h₁
    · rw [Nat.gcd_comm (f i),Nat.gcd_comm (u i)]
      exact both j hj i hi h₁
  rw [translate h,R_dvd_iff,R_dvd_iff]
  exact ⟨fun i hi j hj hn => (all i hi j hj hn).1,fun i hi j hj hn => (all i hi j hj hn).2⟩

end Erdos677.SpectrumTranslate
