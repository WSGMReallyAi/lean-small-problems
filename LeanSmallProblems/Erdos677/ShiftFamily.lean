module

public import LeanSmallProblems.Erdos677.ShiftMiddle

/-!
# 对任意奇素数与任意指数构造整个间距族

只看损耗时，最大比值 p ^ E 可达。给定任意有限素数集，另有任意高
起点使这些素数的全部幂层通过。但在同一个起点上，最高 p 幂通过会
把损耗比压回 1，因而绝无碰撞。
-/

@[expose] public section
namespace Erdos677.ShiftFamily
open Finset ShiftRatio ShiftBinary ShiftMiddle

variable {k d p E : ℕ}

theorem obstruction (hp : p.Prime) (ho : Odd p) (hk : 2 * k + 1 = p ^ (E + 1))
    (hd : d ≡ k [MOD p ^ (E + 1)]) (hl : k ≤ d) (hb : allowance k d = p ^ E) (n : ℕ) :
    lcmInterval (n + d) k ≠ lcmInterval n k := by
  apply ShiftSharp.exclude (size hp ho hk).2 hl _ n
  intro q hq h
  rw [hb] at h
  have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  subst q
  exact ⟨by obtain ⟨t,ht⟩ := ho; omega,vanished hp ho hk hd⟩

theorem select (hp : p.Prime) (ho : Odd p) (hk : 2 * k + 1 = p ^ (E + 1)) (H : ℕ) :
    ∃ d, H ≤ d ∧ k ≤ d ∧ d ≡ k [MOD p ^ (E + 1)] ∧ ¬bad k d ∧ allowance k d = p ^ E := by
  let s := insert 2 (insert p (Nat.lcmUpto k).primeFactors)
  have hs : ∀ r ∈ s, Nat.Prime r := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Nat.prime_two
    rcases mem_insert.mp hr with rfl|hr
    · exact hp
    exact Nat.prime_of_mem_primeFactors hr
  have hk' := (size hp ho hk).2
  let f := fun r => if r = p then k else 0
  let e := fun r => if r = p then E+1 else Nat.log r k + 2
  obtain ⟨d,hl,hh⟩ := ShiftGlue.lift hs (fun r u => u ≡ f r [MOD r ^ e r])
    (fun r _ => ⟨f r,e r,fun _ h => h⟩) (H+k)
  have hd : d ≡ k [MOD p ^ (E + 1)] := by simpa [e,f] using hh p (by simp [s])
  have hz (r : ℕ) (hr : r ∈ s) (hn : r ≠ p) : r ^ (Nat.log r k + 2) ∣ d := by
    exact Nat.modEq_zero_iff_dvd.mp (by simpa [e,f,hn] using hh r hr)
  have hv : 2 * top k ∣ d := by
    have hn : 2 ≠ p := by obtain ⟨t,ht⟩ := ho; omega
    rw [top,mul_comm,← pow_succ]
    exact hz 2 (by simp [s]) hn
  refine ⟨d,by omega,by omega,hd,?_,?_⟩
  · have := (span hk').1
    rw [bad,Nat.mod_eq_zero_of_dvd hv]
    omega
  · refine Nat.eq_of_factorization_eq (positive k d).ne' (pow_pos hp.pos E).ne' ?_
    intro r
    rw [hp.factorization_pow]
    by_cases hr : r = p
    · rw [hr,ShiftRatio.exponent hp hk' (by omega),count hp ho hk hd,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hr]
    by_cases h : r ∣ allowance k d
    · have hr' : r ∣ Nat.lcmUpto k := h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      by_cases hpr : r.Prime
      · have hmem : r ∈ s := mem_insert_of_mem (mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hpr,hr',(Nat.lcmUpto_pos _).ne'⟩))
        rw [ShiftRatio.exponent hpr hk' (by omega),ShiftTree.cap]
        apply sum_eq_zero
        intro a ha
        have he : r^a ∣ d := (pow_dvd_pow r ((mem_Ioc.mp ha).2.trans
          (Nat.le_add_right _ 2))).trans (hz r hmem hr)
        simp [ShiftTree.active,he]
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    · exact Nat.factorization_eq_zero_of_not_dvd h

theorem family (hp : p.Prime) (ho : Odd p) (E H : ℕ) :
    ∃ k d, 2 * k + 1 = p ^ (E + 1) ∧ H ≤ d ∧ k ≤ d ∧ ¬bad k d ∧ allowance k d = p ^ E ∧
      (∀ h, ∃ n, h ≤ n ∧ Period.loss (n + d) k = p ^ E * Period.loss n k) ∧
      ∀ n, lcmInterval (n + d) k ≠ lcmInterval n k := by
  obtain ⟨k,hk⟩ := (ho.pow : Odd (p ^ (E + 1)))
  obtain ⟨d,h₁,h₂,hd,h₃,h₄⟩ := select hp ho hk.symm H
  refine ⟨k,d,hk.symm,h₁,h₂,h₃,h₄,fun h => ?_,obstruction hp ho hk.symm hd h₂ h₄⟩
  have hk' := (size hp ho hk.symm).2
  rw [← h₄]
  exact ShiftSharp.sharp hk' (hk'.trans_le h₂) h

end Erdos677.ShiftFamily
