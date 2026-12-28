module

public import LeanSmallProblems.Erdos677.FoldScreen

/-!
# 对每个长度构造一族全高度无碰撞的间距

二进制折叠间距可任取与 k 除以二商相同的另一个数。其它素数由
平移消去。最后另给出一个保留实际中心和正号的必要条件。
-/

@[expose] public section
namespace Erdos677.FoldFamily
open Finset ShiftPulse ShiftTree ShiftRatio ShiftPeak ShiftBinary FoldClass FoldCut FoldScreen
variable {n k s d : ℕ}

theorem adjacent_bits (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s)
    (hb : k / 2 = s / 2)
    (ho : ∀ p, Nat.Prime p → p ≠ 2 → ∀ j ≤ Nat.log p k, p ^ j ∣ d ∨ p ^ j ∣ k)
    (n : ℕ) : lcmInterval (n + d) k ≠ lcmInterval n k := by
  apply exclude hk hd hs _ n
  rintro ⟨_,p,hp,j,hj,hl,ha,hf⟩
  by_cases h : p = 2
  · subst p
    rw [free,ite_eq_left rfl] at hf
    exact hf (FoldQuotient.coarsen (dvd_pow_self 2 hj.ne') hb)
  exact (ho p hp h j hl).elim ha.2 ha.1

theorem choose (hk : 0 < k) (hs : s ≤ top k) (hne : k ≠ s) (hb : k / 2 = s / 2)
    (H : ℕ) : ∃ d, H ≤ d ∧ k ≤ d ∧ d ≡ s [MOD 2 * top k] ∧ ¬bad k d ∧
    (∀ p, Nat.Prime p → p ≠ 2 → p ^ Nat.log p k ∣ d) ∧
    ∀ n, lcmInterval (n + d) k ≠ lcmInterval n k := by
  let S := insert 2 (Nat.lcmUpto k).primeFactors
  have hp : ∀ p ∈ S, Nat.Prime p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_two
    exact Nat.prime_of_mem_primeFactors h
  let f := fun p => if p = 2 then s else 0
  let e := fun p => Nat.log p k + 2
  obtain ⟨d,hd,hu⟩ := ShiftGlue.lift hp (fun p x => x ≡ f p [MOD p ^ e p])
    (fun p _ => ⟨f p,e p,fun _ h => h⟩) (H + k)
  have h₂ : d ≡ s [MOD 2 * top k] := by
    rw [top,mul_comm,← pow_succ]
    simpa [f,e] using hu 2 (by simp [S])
  have ho (p) (h : Nat.Prime p) (hn : p ≠ 2) : p ^ Nat.log p k ∣ d := by
    by_cases h₀ : Nat.log p k = 0
    · simp [h₀]
    have hv : p ∣ Nat.lcmUpto k := by
      have hh : p ^ 1 ∣ Nat.lcmUpto k := by
        rw [h.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',Nat.factorization_lcmUpto k h]
        omega
      simpa using hh
    have hs' : p ∈ S := mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨h,hv,(Nat.lcmUpto_pos _).ne'⟩)
    exact (pow_dvd_pow p (Nat.le_add_right _ 2)).trans
      (Nat.modEq_zero_iff_dvd.mp (by simpa [f,e,hn] using hu p hs'))
  refine ⟨d,by omega,by omega,h₂,?_,ho,adjacent_bits hk (by omega)
    ⟨hs,Or.inl h₂⟩ hb (fun p h hn j hj => Or.inl ((pow_dvd_pow p hj).trans (ho p h hn)))⟩
  have := (span hk).1
  unfold Nat.ModEq at h₂
  rw [bad,h₂,Nat.mod_eq_of_lt (show s < 2 * top k by omega)]
  omega

theorem every_length (hk : 0 < k) (H : ℕ) : ∃ d, H ≤ d ∧ k ≤ d ∧ ¬bad k d ∧
    ∀ n, lcmInterval (n + d) k ≠ lcmInterval n k := by
  have := (span hk).1
  let s := 2 * (k / 2) + 1 - k % 2
  obtain ⟨d,h₁,h₂,_,h₃,_,hh⟩ := choose hk (s := s) (by unfold s; omega)
    (by unfold s; omega) (by unfold s; omega) H
  exact ⟨d,h₁,h₂,h₃,hh⟩

theorem witness_layer (hk : 0 < k) (hd : k ≤ d) (hs : folded k d s)
    (he : lcmInterval (n + d) k = lcmInterval n k) :
    ∃ p, Nat.Prime p ∧ ∃ j, 0 < j ∧ j ≤ Nat.log p k ∧ live k d s p j ∧
      ¬p ^ j ∣ n + d + n + k + 1 ∧ diff n k d (p ^ j) = 1 := by
  have ht := Period.strict hk (by omega) he
  rw [Period.coef,Period.coef,Nat.gcd_comm (Period.loss (n + d) k)] at ht
  by_contra! hn
  apply ht.not_ge
  apply Nat.div_le_div_right
  apply Nat.le_of_dvd (Period.loss_pos _ _)
  rw [← Nat.factorization_prime_le_iff_dvd (Period.loss_pos _ _).ne' (Period.loss_pos _ _).ne']
  intro p hp
  suffices amount n k d p ≤ 0 by unfold amount at this; omega
  rw [ShiftRatio.read _ _ _ hp,score]
  apply sum_nonpos
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  by_contra! h
  have hu := unit n k d (pow_pos hp.pos j)
  apply hn p hp j hj₁ hj₂ _ _ (by omega)
  · by_contra hl
    exact h.ne' (forced hk hs hp hj₂ (show agree n k d p by rw [agree,he]) hl)
  intro hx
  have hv := Period.fixed_layer (m := n + d) (n := n) (k := k) rfl rfl (by omega) hk hp
    (hx.trans ((dvd_lcm_right d _).trans (dvd_lcm_right k _)))
  rw [loss_read _ _ (pow_pos hp.pos _) (Nat.pow_le_of_le_log hk.ne' hj₂),hv] at h
  omega

end Erdos677.FoldFamily
