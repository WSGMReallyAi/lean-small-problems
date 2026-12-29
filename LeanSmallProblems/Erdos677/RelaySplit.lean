module

public import LeanSmallProblems.Erdos677.RelayLift

/-!
# 保持同一组平移数据时，两类大小检验不能分开实现

固定长度和有限名单后，先选早段及间距，再任意指定要保留的有限精度。
一个代表达到全部早段覆盖，另一个满足晚段严格更小。二者的共同整数、
保留因子、损耗和指定精度下的全部平移读数同时相同。
-/

@[expose] public section
namespace Erdos677.RelaySplit
open Finset Period RelayTrap RelayLift RelayDepth RelayRange RelayFlank RelayGrowth ShiftPeak

variable {k d a x Q : ℕ} {S : Finset ℕ}

theorem match_all (hk : 0 < k) (hd : k ≤ d) (hs : ∀ p ∈ S, Nat.Prime p)
    (h : x ≡ a [MOD cap k d S]) :
    ∀ t, ∀ p ∈ S, agree (x + t) k d p ↔ agree (a + t) k d p := by
  intro t p hp
  have ht := (h.add_right t).of_dvd (dvd_prod_of_mem (fun p => p ^ depth k d p) hp)
  exact ⟨fun he => (at_cap (hs _ hp) hk hd le_rfl).mp ⟨_,ht,he⟩,
    fun he => (at_cap (hs _ hp) hk hd le_rfl).mp ⟨_,ht.symm,he⟩⟩

theorem separate (hk : 2 ≤ k) (hd : k ≤ d) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : loss a k < loss (a + d) k) (ha : passes a k d S) (hQ : 0 < Q) (H : ℕ) :
    ∃ x, H ≤ x ∧ profile x a k d Q ∧ increases x k d = guaranteed a k d ∧
      (∀ t, ∀ p ∈ S ∪ (cross k d).primeFactors,
        agree (x + t) k d p ↔ agree (a + t) k d p) ∧
      retained x k d = lcmInterval a k ∧ common x k d = lcmInterval a k ∧
      flanks (retained x k d) (x + d) k ∧
      lcmInterval (x + d) k < lcmInterval x k ∧
      cross k d < lcmInterval x k ∧ ¬RelayBridge.budget x k d := by
  let U := S ∪ (cross k d).primeFactors
  have hp : ∀ p ∈ U, Nat.Prime p := fun p h =>
    (mem_union.mp h).elim (hs p) Nat.prime_of_mem_primeFactors
  have hk' : 0 < k := by omega
  obtain ⟨x,hx,⟨he,ht⟩,hi,hl⟩ := RelayLift.lift hk' hd (Nat.mul_pos hQ (pos (k := k) (d := d) hp))
    a (2 * cross k d + d + k + 1 + H)
  obtain ⟨hr,hg,_⟩ := still hk' hd ha.1
  have hv := (ht 0).2.2
  simp only [add_zero,hr,hg] at hv
  refine ⟨x,by omega,⟨he.of_dvd (dvd_mul_right _ _),fun t =>
    ⟨(ht t).1,(ht t).2.1.of_dvd (dvd_mul_right _ _),(ht t).2.2⟩⟩,hi,
    match_all hk' hd hp (he.of_dvd (dvd_mul_left _ _)),hv.1,hv.2,?_,?_,
    overflow hk (by omega)⟩
  · exact necessary (by omega) ((hv.1.trans hv.2.symm).dvd.trans (Nat.gcd_dvd_right _ _))
  simpa only [add_zero] using hl 0 (by simpa only [add_zero] using hf)

/-- 量词顺序为先固定 a,d，再允许按这对真实窗口选择任意大的模数。 -/
theorem pair (hk : 4 ≤ k) (hs : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∃ a d, N ≤ a ∧ k ≤ d ∧ loss a k < loss (a + d) k ∧
      passes a k d S ∧ lcmInterval a k < lcmInterval (a + d) k ∧
      ∀ Q, 0 < Q → ∀ H, ∃ x, H ≤ x ∧ profile x a k d Q ∧
        increases x k d = guaranteed a k d ∧
        (∀ t, ∀ p ∈ S ∪ (cross k d).primeFactors,
          agree (x + t) k d p ↔ agree (a + t) k d p) ∧
        retained x k d = lcmInterval a k ∧ common x k d = lcmInterval a k ∧
        flanks (retained x k d) (x + d) k ∧
        lcmInterval (x + d) k < lcmInterval x k ∧
        cross k d < lcmInterval x k ∧ ¬RelayBridge.budget x k d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a,d,ha,hd,_,hf,he,hl⟩ := RelayExit.witnesses hk hs N N
  exact ⟨a,d,ha,hd,hf,he,hl,fun _ hQ => separate (by omega) hd hs hf he hQ⟩

end Erdos677.RelaySplit
