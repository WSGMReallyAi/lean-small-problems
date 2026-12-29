module

public import LeanSmallProblems.Erdos677.StepPerm

/-!
# 从预分配的连续行导出余因子置换

每行的预分配是 h i * a i。周期 W 含 h i 和全部位置差，且与 a i 互素。
-/

@[expose] public section
namespace Erdos677.StepSlot
open Finset StepPerm

variable {S : Finset ℕ} {x W c : ℕ} {a h u v : ℕ → ℕ}

def P (S : Finset ℕ) (a : ℕ → ℕ) := ∏ i ∈ S, a i

lemma cross (hw : ∀ i ∈ S, ∀ j ∈ S, i < j → j - i ∣ W)
    (hc : ∀ i ∈ S, (a i).Coprime W)
    (hu : ∀ i ∈ S, x + i = h i * (a i * u i)) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) : (a i).Coprime (u j) := by
  have h₁ : a i ∣ x + i := by
    rw [hu i hi]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₂ : u j ∣ x + j := by
    rw [hu j hj]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h₃ := (Nat.gcd_dvd_left (a i) (u j)).trans h₁
  have h₄ := (Nat.gcd_dvd_right (a i) (u j)).trans h₂
  have hd : (a i).gcd (u j) ∣ W := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact (show (a i).gcd (u j) ∣ i - j by
        rw [show i - j = x + i - (x + j) by omega]
        exact Nat.dvd_sub h₃ h₄).trans (hw j hj i hi hl)
    · exact (show (a i).gcd (u j) ∣ j - i by
        rw [show j - i = x + j - (x + i) by omega]
        exact Nat.dvd_sub h₄ h₃).trans (hw i hi j hj hl)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd).trans
    (hc i hi).gcd_eq_one.dvd)

lemma coefficient (ha : ∀ i ∈ S, 0 < a i)
    (hc : ∀ i ∈ S, (a i).Coprime W)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hv : ∀ i ∈ S, h i * (a i * v i) = W * P S a) :
    ∀ i ∈ S, (a i).Coprime (v i) := by
  intro i hi
  have he : h i * v i = W * ∏ j ∈ S.erase i, a j := by
    apply Nat.mul_left_cancel (ha i hi)
    rw [mul_left_comm (a i) (h i),hv i hi,P,mul_left_comm (a i) W,mul_prod_erase _ _ hi]
  apply Nat.Coprime.of_dvd_right (dvd_mul_left (v i) (h i))
  rw [he]
  exact (hc i hi).mul_right (Nat.coprime_prod_right_iff.mpr fun j hj =>
    hp hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)

lemma shift (hu : ∀ i ∈ S, x + i = h i * (a i * u i))
    (hv : ∀ i ∈ S, h i * (a i * v i) = W * P S a) (s : ℕ) :
    ∀ i ∈ S, x + W * P S a * s + i = h i * (a i * (u i + v i * s)) := by
  intro i hi
  rw [add_right_comm,hu i hi,← hv i hi]
  ring

theorem prescribe (hw : ∀ i ∈ S, ∀ j ∈ S, i < j → j - i ∣ W)
    (hh : ∀ i ∈ S, h i ∣ W) (ha : ∀ i ∈ S, 0 < a i)
    (hc : ∀ i ∈ S, (a i).Coprime W)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hu : ∀ i ∈ S, x + i = h i * (a i * u i))
    (hv : ∀ i ∈ S, h i * (a i * v i) = W * P S a)
    (hc' : (P S a).Coprime c) (r : ℕ) :
    ∃! s, s < P S a ∧ c * value S u v s ≡ r [MOD P S a] := by
  have hr (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : j ≠ i) :
      a i ∣ v j ∧ (a i).Coprime (u j) := by
    refine ⟨?_,cross hw hc hu hi hj hne⟩
    have he : a i ∣ h j * (a j * v j) := by
      rw [hv j hj]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem a hi) _
    exact (hp hi hj hne.symm).dvd_of_dvd_mul_left
      ((Nat.Coprime.of_dvd_right (hh j hj) (hc i hi)).dvd_of_dvd_mul_left he)
  apply onto (show 0 < P S a from prod_pos ha)
  intro i j
  exact ⟨fun h' => (exact_iff hp (coefficient ha hc hp hv) hr).mp
    (Nat.ModEq.cancel_left_of_coprime hc'.gcd_eq_one h'),
    fun h' => ((exact_iff hp (coefficient ha hc hp hv) hr).mpr h').mul_left _⟩

end Erdos677.StepSlot
