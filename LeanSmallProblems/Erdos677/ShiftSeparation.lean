module

public import LeanSmallProblems.Erdos677.ShiftUnit

/-!
# 固定损耗比与有限批全部镜像位置同时通过，真实乘积仍不可能相等
-/

@[expose] public section
namespace Erdos677.ShiftSeparation
open Finset ShiftRatio ShiftBinary Period MirrorCost

variable {k d p l a : ℕ}

theorem absent (hk : 0 < k) (hd : 0 < d) (hp : Nat.Prime p)
    (h : p ^ Nat.log p k ∣ d ∨ p ^ Nat.log p k ∣ k) : ¬p ∣ allowance k d := by
  have he : (allowance k d).factorization p = 0 := by
    rw [ShiftRatio.exponent hp hk hd,ShiftTree.cap]
    apply sum_eq_zero
    intro e he
    have hh := pow_dvd_pow p (mem_Ioc.mp he).2
    rcases h with hv|hv <;> simp [ShiftTree.active,hh.trans hv]
  intro ht
  have hh := (hp.pow_dvd_iff_le_factorization (positive k d).ne' (k := 1)).mp (by simpa using ht)
  omega

theorem select (hp : p.Prime) (hop : Odd p) (hl : l.Prime) (hol : Odd l) (hpl : p ≠ l)
    (hk : k = p ^ a) (H : ℕ) :
    ∃ d, H ≤ d ∧ k ≤ d ∧ k ∣ d ∧ ¬p * k ∣ d ∧ 2 * top k ∣ d ∧
      d ≡ 1 [MOD l ^ (Nat.log l k + 1)] ∧
      ∀ r, Nat.Prime r → r ∣ allowance k d → r = l := by
  let s := insert 2 (insert p (insert l (Nat.lcmUpto k).primeFactors))
  have hs : ∀ r ∈ s, Nat.Prime r := by
    simp only [s,forall_mem_insert]
    exact ⟨Nat.prime_two,hp,hl,fun _ h => Nat.prime_of_mem_primeFactors h⟩
  let f := fun r => if r = p then k else if r = l then 1 else 0
  let e := fun r => if r = p then a+1 else Nat.log r k + 2
  obtain ⟨d,h₀,hh⟩ := ShiftGlue.lift hs (fun r u => u ≡ f r [MOD r ^ e r])
    (fun r _ => ⟨f r,e r,fun _ h => h⟩) (H+k)
  have hk' : 0 < k := hk.symm ▸ pow_pos hp.pos a
  have hm : d ≡ k [MOD p * k] := by
    have he : p * k = p^(a+1) := by rw [hk,pow_succ']
    rw [he]
    simpa [e,f] using hh p (by simp [s])
  have hv : k ∣ d := Nat.modEq_zero_iff_dvd.mp
    ((hm.of_dvd (dvd_mul_left k p)).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hn : ¬p * k ∣ d := by
    intro h
    have ht := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    exact (Nat.mul_lt_mul_of_pos_right hp.one_lt hk').not_ge
      (by simpa using Nat.le_of_dvd hk' ht)
  have hz (r : ℕ) (hr : r ∈ s) (hn : r ≠ p) (ht : r ≠ l) : r ^ (Nat.log r k + 2) ∣ d :=
    Nat.modEq_zero_iff_dvd.mp (by simpa [e,f,hn,ht] using hh r hr)
  refine ⟨d,by omega,by omega,hv,hn,?_,?_,?_⟩
  · have h₁ : 2 ≠ p := by obtain ⟨t,ht⟩ := hop; omega
    have h₂ : 2 ≠ l := by obtain ⟨t,ht⟩ := hol; omega
    rw [top,mul_comm,← pow_succ]
    exact hz 2 (by simp [s]) h₁ h₂
  · have ht : d ≡ 1 [MOD l ^ (Nat.log l k + 2)] := by
      simpa [e,f,hpl.symm] using hh l (by simp [s])
    exact ht.of_dvd (pow_dvd_pow _ (by omega))
  · intro r hr hu
    by_contra hrl
    apply absent hk' (by omega : 0 < d) hr _ hu
    by_cases hrp : r = p
    · subst r
      right
      rw [hk,Nat.log_pow hp.one_lt a]
    have hm' := hu.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have ht : r ∈ s := by
      have := Nat.mem_primeFactors.mpr ⟨hr,hm',(Nat.lcmUpto_pos k).ne'⟩
      simp [s,this]
    exact Or.inl ((pow_dvd_pow r (Nat.le_add_right _ 2)).trans (hz r ht hrp hrl))

theorem separation (hp : p.Prime) (hop : Odd p) (hl : l.Prime) (hol : Odd l)
    (hpl : p ≠ l) (hr : l ≡ 1 [MOD p]) (hk : k = p ^ a) (hb : l ≤ k) (H : ℕ) :
    ∃ d, H ≤ d ∧ k ≤ d ∧ (∀ n, lcmInterval (n + d) k ≠ lcmInterval n k) ∧
      ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → ∀ T : ℕ, ∃ n, T ≤ n ∧
        loss (n + d) k = l * loss n k ∧
        ∀ q ∈ s, ∀ i ∈ Icc 1 k, ¬q ∣ cost (n + d) n k i := by
  obtain ⟨d,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := select hp hop hl hol hpl hk H
  have hk' := hl.pos.trans_le hb
  have hn : ¬l ∣ k := by
    rw [hk]
    exact fun h => hpl ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)).symm
  refine ⟨d,h₁,h₂,ShiftLucas.exclude hp hk (hk'.trans_le h₂) h₃ h₄ ?_,?_⟩
  · intro r hpr hv
    rw [h₇ r hpr hv]
    exact hr
  · exact fun _ h => ShiftUnit.realize hk' h₂ hl hol h₅ (ShiftUnit.live hl hb hn h₆) h

end Erdos677.ShiftSeparation
