module

public import LeanSmallProblems.Erdos677.FoldFamily

/-!
# 有限素数检验排空间距的稀疏性

最高活跃层被消去，迫使长度落入一个狭窄区间。对每个固定正指数，
这样的区间在不同奇素数处两两分离。其余相关最高幂必须同时整除间距。
-/

@[expose] public section
namespace Erdos677.FoldRange
open Finset ShiftPulse ShiftTree ShiftRatio ShiftPeak FoldClass FoldCut FoldScreen
variable {k d s p r E : ℕ}

def band (k p E : ℕ) :=
  (p - 1) * p ^ E ≤ 2 * k ∧ 2 * k ≤ (p + 1) * p ^ E

instance (k p E : ℕ) : Decidable (band k p E) := by unfold band; infer_instance

theorem narrow (hp : 0 < p) (ht : k < p ^ (E + 1)) (h : ShiftLift.full k d (p ^ E) p) :
    band k p E := by
  rw [pow_succ] at ht
  let w := width k d (p ^ E * p)
  have hl : w ≤ k ∧ w ≤ p ^ E * p - k := by
    unfold w width
    rw [Nat.mod_eq_of_lt ht]
    omega
  have he : 2 * (w / p ^ E) + 1 = p := h
  have hh := Nat.div_mul_le_self w (p ^ E)
  have h₁ : (p - 1) * p ^ E ≤ 2 * w := by
    rw [show p - 1 = 2 * (w / p ^ E) by omega,mul_assoc]
    exact Nat.mul_le_mul_left _ hh
  have h₂ : (p - 1) * p ^ E + p ^ E = p ^ E * p := by
    rw [← Nat.succ_mul,show (p - 1).succ = p by omega,mul_comm]
  rw [band,add_mul,one_mul,mul_comm p]
  omega

lemma disjoint (he : 0 < E) (h : p + 2 ≤ r) (ha : band k p E) (hb : band k r E) : False := by
  have h₁ : (p + 1) * p ^ E < (r - 1) * r ^ E :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : p < r) he.ne') (by omega : 0 < p + 1))
      (Nat.mul_le_mul_right _ (by omega))
  exact h₁.not_ge (hb.1.trans ha.2)

theorem sparse (he : 0 < E) (hp : Odd p) (hr : Odd r) (ha : band k p E)
    (hb : band k r E) : p = r := by
  obtain ⟨a,ha'⟩ := hp
  obtain ⟨b,hb'⟩ := hr
  have h₁ : ¬ p + 2 ≤ r := fun h => disjoint he h ha hb
  have h₂ : ¬ r + 2 ≤ p := fun h => disjoint he h hb ha
  omega

theorem obstruction (hne : k ≠ s) (hp : Nat.Prime p) (ho : p ≠ 2)
    (h : ¬survives k d s) :
    p ^ Nat.log p k ∣ k ∨ p ^ Nat.log p k ∣ d ∨ band k p (Nat.log p k) := by
  by_cases hv : p ^ Nat.log p k ∣ k
  · exact Or.inl hv
  by_cases hu : p ^ Nat.log p k ∣ d
  · exact Or.inr (Or.inl hu)
  have he : 0 < Nat.log p k := Nat.pos_of_ne_zero (fun he => hv (by simp [he]))
  refine Or.inr (Or.inr (narrow (d := d) hp.pos (Nat.lt_pow_succ_log_self hp.one_lt k) ?_))
  by_contra hh
  apply h
  refine ⟨hne,p,hp,Nat.log p k,he,le_rfl,⟨hv,hu⟩,?_⟩
  simpa [free,ho] using hh

def neededPrimes (k : ℕ) := (range (k + 1)).filter fun p =>
  Nat.Prime p ∧ p ≠ 2 ∧ ¬p ^ Nat.log p k ∣ k ∧ ¬band k p (Nat.log p k)

def modulus (k : ℕ) := ∏ p ∈ neededPrimes k, p ^ Nat.log p k

theorem divides (hne : k ≠ s) (h : ¬survives k d s) : modulus k ∣ d := by
  unfold modulus
  rw [← Int.natCast_dvd_natCast,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hne
    have h₁ := (mem_filter.mp ha).2.1
    have h₂ := (mem_filter.mp hb).2.1
    exact (Nat.coprime_pow_primes _ _ h₁ h₂ hne).isCoprime
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hp).2
  exact Int.natCast_dvd_natCast.mpr
    (((obstruction hne h₁ h₂ h).resolve_left h₃).resolve_right h₄)

theorem of_survives (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s) (hh : survives k d s)
    {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    ∃ a, H ≤ a ∧ (∀ p ∈ S, agree a k d p) ∧ Period.loss a k < Period.loss (a + d) k := by
  let T := insert 2 (S ∪ (allowance k d).primeFactors)
  have ht : ∀ p ∈ T, Nat.Prime p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_two
    exact (mem_union.mp h).elim (hp p) Nat.prime_of_mem_primeFactors
  obtain ⟨a,ha,he,h₁⟩ := (possible hk hd hs ht (mem_insert_self ..)
    (fun _ h => mem_insert_of_mem (mem_union_right _ h)) H).mpr hh
  exact ⟨a,ha,fun p h => he p (mem_insert_of_mem (mem_union_left _ h)),h₁⟩

theorem short (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s) (hne : k ≠ s)
    (hl : d < modulus k) {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    ∃ a, H ≤ a ∧ (∀ p ∈ S, agree a k d p) ∧ Period.loss a k < Period.loss (a + d) k := by
  exact of_survives hk hd hs
    (of_not_not fun h => hl.not_ge (Nat.le_of_dvd (hk.trans_le hd) (divides hne h))) hp H

end Erdos677.FoldRange
