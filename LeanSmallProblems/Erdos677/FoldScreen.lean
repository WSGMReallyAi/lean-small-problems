module

public import LeanSmallProblems.Erdos677.FoldCut

/-!
# 有限素数检验与严格损耗增长的分界

只要有一层自由，所有素数的正端点就能在任意高处共同实现。
固定的检验集合包含二和可能影响损耗比的全部素数。
-/

@[expose] public section
namespace Erdos677.FoldScreen
open Finset ShiftPulse ShiftTree ShiftRatio ShiftPeak ShiftBinary FoldClass FoldCut
variable {n k d s p j : ℕ} {S : Finset ℕ}

def survives (k d s : ℕ) := k ≠ s ∧
  ∃ p, Nat.Prime p ∧ ∃ j, 0 < j ∧ j ≤ Nat.log p k ∧ live k d s p j

theorem sharp (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s) (hne : k ≠ s)
    (hp : ∀ p ∈ S, Nat.Prime p) (z : ℕ → ℤ) (hz : ∀ p, z p = 1 ∨ z p = -1) (H : ℕ) :
    ∃ a, H ≤ a ∧ (∀ p ∈ S, agree a k d p) ∧
      ∀ p, Nat.Prime p → amount a k d p = z p * budget k d s p := by
  let T := S ∪ (allowance k d).primeFactors
  have ht (p) (h : p ∈ T) : Nat.Prime p :=
    (mem_union.mp h).elim (hp p) Nat.prime_of_mem_primeFactors
  have hu (p) (h : p ∈ T) : ∃ a i : ℕ, ∀ m, m ≡ a [MOD p ^ i] →
      agree m k d p ∧ amount m k d p = z p * budget k d s p := by
    obtain ⟨a,he,ha⟩ := attain hk hs hne (ht p h) (hz p)
    obtain ⟨i,hi⟩ := ShiftGlue.box (ht p h) hk a he
    exact ⟨a,i,fun m hm => ⟨(hi m hm).1,(hi m hm).2.trans ha⟩⟩
  obtain ⟨a,ha,h⟩ := ShiftGlue.lift ht _ hu H
  refine ⟨a,ha,fun p hv => (h p (mem_union_left _ hv)).1,fun p hp' => ?_⟩
  by_cases h' : p ∈ (allowance k d).primeFactors
  · exact (h p (mem_union_right _ h')).2
  obtain ⟨b,_,hb⟩ := attain hk hs hne hp' (hz p)
  exact (ShiftSpec.outside hk hd hp' h' a).trans
    ((ShiftSpec.outside hk hd hp' h' b).symm.trans hb)

theorem needed (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s)
    (h₂ : 2 ∈ S) (hS : (allowance k d).primeFactors ⊆ S)
    (he : ∀ p ∈ S, agree n k d p) (hl : Period.loss n k < Period.loss (n + d) k) :
    survives k d s := by
  have hne : k ≠ s := by
    intro h
    have hh : reachable n k d 2 1 := ⟨n,Nat.ModEq.refl _,he 2 h₂⟩
    rw [binary hk (one_dvd _) hs,gate,h] at hh
    exact hh rfl
  refine ⟨hne,?_⟩
  by_contra! hn
  apply hl.ne
  apply Nat.eq_of_factorization_eq (Period.loss_pos _ _).ne' (Period.loss_pos _ _).ne'
  intro p
  by_cases hp : p.Prime
  · have hz : amount n k d p = 0 := by
      by_cases ht : p ∈ (allowance k d).primeFactors
      · rw [ShiftRatio.read _ _ _ hp,score]
        apply sum_eq_zero
        intro j hj
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
        exact forced hk hs hp h₂ (he p (hS ht)) (hn p hp j h₁ h₂)
      exact ShiftSpec.outside hk hd hp ht n
    unfold amount at hz
    omega
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma positive (hj : 0 < j) (hl : j ≤ Nat.log p k) (h : live k d s p j) :
    0 < budget k d s p := by
  unfold budget cap
  rw [sum_boole]
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj,before hl h⟩,h.1⟩⟩

theorem possible (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s)
    (hp : ∀ p ∈ S, Nat.Prime p) (h₂ : 2 ∈ S) (hS : (allowance k d).primeFactors ⊆ S)
    (H : ℕ) :
    (∃ a, H ≤ a ∧ (∀ p ∈ S, agree a k d p) ∧ Period.loss a k < Period.loss (a + d) k)
      ↔ survives k d s := by
  refine ⟨fun ⟨_,_,he,hl⟩ => needed hk hd hs h₂ hS he hl,?_⟩
  rintro ⟨hne,p,hp',j,hj,hl,h⟩
  obtain ⟨a,ha,he,hu⟩ := sharp hk hd hs hne hp (fun _ => 1) (fun _ => Or.inl rfl) H
  have h₀ (r) (hr : Nat.Prime r) := hu r hr
  simp only [one_mul,amount] at h₀
  have h₁ : Period.loss a k ∣ Period.loss (a + d) k := by
    rw [← Nat.factorization_prime_le_iff_dvd
      (Period.loss_pos _ _).ne' (Period.loss_pos _ _).ne']
    intro r hr
    have := h₀ r hr
    omega
  refine ⟨a,ha,he,(Nat.le_of_dvd (Period.loss_pos _ _) h₁).lt_of_ne ?_⟩
  intro ht
  have := h₀ p hp'
  rw [ht] at this
  have := positive hj hl h
  omega

theorem exclude (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s)
    (h : ¬survives k d s) (n : ℕ) : lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro he
  have ht := Period.strict hk (by omega) he
  rw [Period.coef,Period.coef,Nat.gcd_comm (Period.loss (n + d) k)] at ht
  apply h
  refine needed (n := n) hk hd hs (S := insert 2 (allowance k d).primeFactors) (mem_insert_self ..)
    (subset_insert ..) (fun _ _ => by rw [agree,he]) ?_
  by_contra! hh
  exact ht.not_ge (Nat.div_le_div_right hh)

end Erdos677.FoldScreen
