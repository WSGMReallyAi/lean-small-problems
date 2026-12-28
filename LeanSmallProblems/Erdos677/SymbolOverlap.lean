module

public import LeanSmallProblems.Erdos677.Period
public import Mathlib.NumberTheory.Bertrand

/-!
# 每个长度的重叠起点

取 k/2 与 k 之间的一个素数 p。使右窗口末项为 2p，两起点相差一。
重叠部分同时供应被替换掉的两个端点。
-/

@[expose] public section
namespace Erdos677.SymbolOverlap
open Finset Period
variable {n k p : ℕ}

lemma take_prime (hk : 4 ≤ k) : ∃ p, p.Prime ∧ p < k ∧ k < 2 * p := by
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  refine ⟨p, hp, ?_, by omega⟩
  rcases hp.eq_two_or_odd with h|h <;> omega

lemma overlap (hk : 4 ≤ k) (hp : p.Prime) (hl : p < k) (he : n + 1 + k = 2 * p) :
    lcmInterval (n + 1) k = lcmInterval n k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    change i ∣ lcmInterval n k
    by_cases hi' : i ≤ n+k
    · exact dvd_lcmInterval (by omega) hi'
    rw [show i = 2*p by omega]
    have hp' := hp.eq_two_or_odd'.resolve_left (by omega)
    apply hp'.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd
    · exact (dvd_mul_right 2 (p-1)).trans (dvd_lcmInterval (by omega) (by omega))
    exact dvd_lcmInterval (by omega) (by omega)
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
  change i ∣ lcmInterval (n + 1) k
  by_cases hi' : n+1 < i
  · exact dvd_lcmInterval hi' (by omega)
  exact (dvd_mul_left i 2).trans (dvd_lcmInterval (by omega) (by omega))

lemma shift (n k : ℕ) :
    prodI (n + 1) k * (n + 1) = prodI n k * (n+1+k) := by
  induction k with
  | zero => simp [prodI]
  | succ k ih =>
    rw [prodI, prodI, mul_assoc, ih, show n+1+k = n+k+1 by omega,
      show n+1+k.succ = n+k+1+1 by omega]
    ac_rfl

lemma ends (he : lcmInterval (n + 1) k = lcmInterval n k) :
    (n+1+k) * coef n (n + 1) k = (n + 1) * coef (n + 1) n k := by
  have hh := (exact_ratio _ _ _).mp he
  have hp : 0 < prodI n k := lt_of_lt_of_le (by positivity) (pow_le_prodI n k)
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← mul_assoc, ← shift]
  calc
    _ = (prodI (n + 1) k * coef n (n + 1) k) * (n + 1) := by ac_rfl
    _ = _ := by rw [hh]; ac_rfl

theorem start (hk : 4 ≤ k) :
    ∃ n p, p.Prime ∧ p < k ∧ k < 2 * p ∧ n + 1 + k = 2 * p ∧
      lcmInterval (n + 1) k = lcmInterval n k ∧
      coef n (n + 1) k < coef (n + 1) n k ∧ p ∣ coef (n + 1) n k := by
  obtain ⟨p, hp, hl, hu⟩ := take_prime hk
  let n := 2*p-k-1
  have eq : n + 1 + k = 2 * p := by unfold n; omega
  have he := overlap hk hp hl eq
  have hh := ends he
  refine ⟨n, p, hp, hl, hu, eq, he, ?_, ?_⟩
  · have ht := Nat.mul_lt_mul_of_pos_right (show n+1 < n+1+k by omega) (coef_pos n (n + 1) k)
    by_contra! h
    exact ht.not_ge (hh.trans_le (Nat.mul_le_mul_left _ h))
  have hd : p ∣ (n + 1) * coef (n + 1) n k := by
    rw [← hh, eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (hp.dvd_or_dvd hd).resolve_left fun h =>
    (show n+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) h)

end Erdos677.SymbolOverlap
