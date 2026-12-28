module

public import LeanSmallProblems.Erdos677.PascalShare

/-!
# 每个长度至少四时，最高幂表总留有两个不同的允许值

取长度一半与长度之间的素数。即使给定最高幂是最小可能值，
下一禁止幂也足够远，第一层仍能自由取值。
-/

@[expose] public section
namespace Erdos677.PascalTwo
open Finset PascalPeak PascalPack PascalRoom PascalLimit

variable {k r G p : ℕ}

theorem large_prime (hk : 4 ≤ k) : ∃ p : ℕ, p.Prime ∧ k < 2 * p ∧ p < k := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  refine ⟨p,hp,by omega,?_⟩
  by_contra! h
  have hd : 2 ∣ p := ⟨k / 2,by omega⟩
  rcases (Nat.dvd_prime hp).mp hd with h₁|h₁ <;> omega

theorem one_layer (hk : 4 ≤ k) (hp : p.Prime) (hl : k < 2 * p) (hu : p < k)
    (hg : 0 < G) (hd : Nat.lcmUpto k ∣ G) :
    ¬p ∣ k ∧ 1 ≤ free k p (G.factorization p) := by
  have h₀ : ¬p ∣ k := by
    intro h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) (Nat.dvd_sub h (dvd_refl p))
    omega
  have h₁ : 1 ≤ Nat.log p k :=
    (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr (by simpa using hu.le)
  have h₂ := (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_pos _).ne' hg.ne').mpr hd p hp
  rw [Nat.factorization_lcmUpto k hp] at h₂
  have h₃ : p + k ≤ p ^ (G.factorization p + 1) := by
    calc
      _ ≤ p * 3 := by omega
      _ ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
  have h₄ : 1 ≤ depth k p (G.factorization p) := by
    refine le_min h₁ ((Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr ?_)
    rw [pow_one]
    omega
  refine ⟨h₀,?_⟩
  unfold free room
  have h₅ := single_le_sum (f := fun j => if p ^ j ∣ k then (0 : ℕ) else 1)
    (fun _ _ => Nat.zero_le _) (mem_Ioc.mpr ⟨Nat.zero_lt_one,h₄⟩)
  simpa only [pow_one, ite_eq_right h₀] using h₅

theorem both (hk : 4 ≤ r + 1) (hp : p.Prime) (hl : r + 1 < 2 * p) (hu : p < r + 1)
    (hg : 0 < G) (hd : Nat.lcmUpto (r + 1) ∣ G) :
    budget r ∈ labels r G ∧ budget r / p ∈ labels r G ∧ budget r / p < budget r := by
  obtain ⟨h₀,h₁⟩ := one_layer hk hp hl hu hg hd
  have hh : r + 1 ∣ Nat.lcmUpto (r + 1) := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval (by omega) (by omega)
  have h₂ : p ∣ budget r := by
    suffices h : p ^ 1 ∣ budget r by simpa using h
    rw [hp.pow_dvd_iff_le_factorization (positive r).ne']
    rw [budget,Nat.factorization_div hh,Finsupp.tsub_apply,Nat.factorization_lcmUpto _ hp,
      Nat.factorization_eq_zero_of_not_dvd h₀,tsub_zero]
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr (by simpa using hu.le)
  refine ⟨mem.mpr ⟨dvd_rfl,fun _ _ => Nat.le_add_right _ _⟩,
    mem.mpr ⟨Nat.div_dvd_of_dvd h₂,?_⟩,Nat.div_lt_self (positive r) hp.one_lt⟩
  intro q hq
  rw [Nat.factorization_div h₂,Finsupp.tsub_apply]
  by_cases he : q = p
  · rw [he,hp.factorization_self]
    omega
  have h₃ : ¬q ∣ p := fun h =>
    he (((Nat.dvd_prime hp).mp h).resolve_left (Nat.prime_of_mem_primeFactors hq).ne_one)
  rw [Nat.factorization_eq_zero_of_not_dvd h₃,tsub_zero]
  exact Nat.le_add_right _ _

theorem never_single (hk : 4 ≤ r + 1) (hg : 0 < G) (hd : Nat.lcmUpto (r + 1) ∣ G) :
    1 < (labels r G).card := by
  obtain ⟨p,hp,hl,hu⟩ := large_prime hk
  obtain ⟨h₁,h₂,h₃⟩ := both hk hp hl hu hg hd
  exact Finset.one_lt_card.mpr ⟨_,h₁,_,h₂,h₃.ne'⟩

theorem ordered_pair (hk : 4 ≤ r + 1) (hg : 0 < G) (hd : Nat.lcmUpto (r + 1) ∣ G)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (H : ℕ) :
    ∃ a b, H ≤ a ∧ a + (r + 1) ≤ b ∧ top b r < top a r ∧
      matchOn r G (s ∪ G.primeFactors) a ∧ matchOn r G (s ∪ G.primeFactors) b ∧
      (lcmInterval a (r + 1)).gcd (lcmInterval b (r + 1)) = G ∧
      G < lcmInterval a (r + 1) ∧ G < lcmInterval b (r + 1) := by
  obtain ⟨p,hp,hl,hu⟩ := large_prime hk
  obtain ⟨h₁,h₂,h₃⟩ := both hk hp hl hu hg hd
  have h₄ : ∀ p ∈ s ∪ G.primeFactors, Nat.Prime p := by
    intro p hn
    rcases mem_union.mp hn with he|he
    · exact hs p he
    exact Nat.prime_of_mem_primeFactors he
  obtain ⟨a,ha,he,h₅,_,h₆,_⟩ := PascalShare.attach hg hd h₁ h₄ hg dvd_rfl (G + H)
  obtain ⟨b,hb,hf,h₇,_,_,h₈⟩ := PascalShare.attach hg hd h₂ h₄
    (lcmInterval_pos _ _) h₆ (a + (r + 1))
  refine ⟨a,b,by omega,hb,by rw [he,hf]; exact h₃,h₅,h₇,(Nat.gcd_comm _ _).trans h₈,?_,?_⟩
  · exact lt_of_lt_of_le (by omega : G < a + 1)
      (Nat.le_of_dvd (lcmInterval_pos _ _) (dvd_lcmInterval (by omega) (by omega)))
  · exact lt_of_lt_of_le (by omega : G < b + 1)
      (Nat.le_of_dvd (lcmInterval_pos _ _) (dvd_lcmInterval (by omega) (by omega)))

end Erdos677.PascalTwo
