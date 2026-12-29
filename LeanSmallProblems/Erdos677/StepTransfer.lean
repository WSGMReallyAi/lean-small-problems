module

public import Mathlib

/-!
# 保持一侧连续时的分配恒等式

把高层分成预先指定的 a 和余下的 t。允许把 a 改分为 b。
-/

@[expose] public section
namespace Erdos677.StepTransfer
open Finset

variable {S : Finset ℕ} {W x : ℕ} {a b t h u : ℕ → ℕ}

lemma separate (hw : ∀ i ∈ S, ∀ j ∈ S, i < j → j - i ∣ W)
    (hc : ∀ i ∈ S, (u i).Coprime W) (hf : ∀ i ∈ S, u i ∣ x + i) :
    Set.Pairwise S (fun i j => (u i).Coprime (u j)) := by
  have aux (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : i < j) : (u i).Coprime (u j) := by
    have hd : (u i).gcd (u j) ∣ j - i := by
      rw [show j - i = x + j - (x + i) by omega]
      exact Nat.dvd_sub ((Nat.gcd_dvd_right _ _).trans (hf j hj))
        ((Nat.gcd_dvd_left _ _).trans (hf i hi))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (hd.trans (hw i hi j hj he))).trans (by rw [(hc i hi).gcd_eq_one]))
  intro i hi j hj he
  rcases lt_or_gt_of_ne he with hij|hij
  · exact aux i hi j hj hij
  · exact (aux j hj i hi hij).symm

lemma join (hp : Set.Pairwise S (fun i j => (u i).Coprime (u j)))
    (hc : ∀ i ∈ S, (u i).Coprime (S.lcm h)) :
    S.lcm (fun i => h i * u i) = S.lcm h * ∏ i ∈ S, u i := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun i hi => Nat.mul_dvd_mul (dvd_lcm hi) (dvd_prod_of_mem u hi)
  · apply (Nat.coprime_prod_left_iff.mpr hc).symm.mul_dvd_of_dvd_of_dvd
    · exact lcm_dvd fun i hi => (dvd_mul_right _ _).trans (dvd_lcm (b := i) hi)
    · rw [← lcm_eq_prod (s := S) (f := u) hp]
      exact lcm_dvd fun i hi => (dvd_mul_left _ _).trans (dvd_lcm (b := i) hi)

lemma shift (hp : Set.Pairwise S (fun i j => (a i * t i).Coprime (a j * t j)))
    (ht : ∀ i ∈ S, (t i).Coprime (a i)) (he : ∏ i ∈ S, a i = ∏ i ∈ S, b i) :
    ∀ i ∈ S, ∀ j ∈ S, (t i).Coprime (b j) := by
  intro i hi j hj
  apply Nat.Coprime.of_dvd_right (dvd_prod_of_mem b hj)
  rw [← he, Nat.coprime_prod_right_iff]
  intro l hl
  by_cases hil : i = l
  · exact hil ▸ ht i hi
  exact (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (hp hi hl hil)).of_dvd_right
    (dvd_mul_right _ _)

lemma transport (hp : Set.Pairwise S (fun i j => (a i * t i).Coprime (a j * t j)))
    (ht : ∀ i ∈ S, (t i).Coprime (a i)) (he : ∏ i ∈ S, a i = ∏ i ∈ S, b i)
    (hb : Set.Pairwise S (fun i j => (b i).Coprime (b j))) :
    Set.Pairwise S (fun i j => (b i * t i).Coprime (b j * t j)) := by
  have h := shift hp ht he
  intro i hi j hj hij
  have h₁ := Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (hp hi hj hij)
  have h₂ := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) h₁
  exact ((hb hi hj hij).mul_right (h j hj i hi).symm).mul_left
    ((h i hi j hj).mul_right h₂)

lemma units {r s : ℕ → ℕ}
    (ha : ∀ i ∈ S, (a i).Coprime W)
    (he : ∀ i ∈ S, r i * b i ≡ s i * a i [MOD W])
    (hf : ∀ i ∈ S, a i * t i ≡ r i [MOD W]) :
    ∀ i ∈ S, b i * t i ≡ s i [MOD W] := by
  intro i hi
  apply Nat.ModEq.cancel_left_of_coprime (ha i hi).symm.gcd_eq_one
  rw [show a i * (b i * t i) = a i * t i * b i by ring, mul_comm (a i) (s i)]
  exact ((hf i hi).mul_right (b i)).trans (he i hi)

end Erdos677.StepTransfer
