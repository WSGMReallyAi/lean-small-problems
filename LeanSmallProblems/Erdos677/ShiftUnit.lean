module

public import LeanSmallProblems.Erdos677.ShiftSpec
public import LeanSmallProblems.Erdos677.ShiftLucas

/-!
# 保留损耗比大于一和所有指定镜像检验，仍能由数位排除碰撞

以下先指定分母为一、分子为一个奇素数的比值。
-/

@[expose] public section
namespace Erdos677.ShiftUnit
open Finset ShiftRatio ShiftTree ShiftPeak ShiftBinary Period MirrorCost

variable {k d l : ℕ} {s : Finset ℕ}

theorem live (hl : Nat.Prime l) (hk : l ≤ k) (hn : ¬l ∣ k)
    (hd : d ≡ 1 [MOD l ^ (Nat.log l k + 1)]) : 1 ≤ limit k d l := by
  have h₁ : 0 < Nat.log l k := Nat.le_log_of_pow_le hl.one_lt (by simpa)
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  rw [limit,hN,ShiftBack.safe]
  rw [hN,pow_succ] at hd
  have hv : 1 < l ^ (N + 1) := one_lt_pow₀ hl.one_lt (by omega)
  have hg : 1 < l ^ (N + 1) * l := one_lt_mul_of_lt_of_le hv hl.one_lt.le
  have he : d % (l ^ (N + 1) * l) = 1 := Eq.trans hd (Nat.mod_eq_of_lt hg)
  have hw : ShiftPulse.width k d (l ^ (N + 1) * l) ≤ 1 := by
    unfold ShiftPulse.width
    rw [he]
    omega
  have hne : ¬ShiftLift.full k d (l ^ (N + 1)) l := by
    unfold ShiftLift.full
    rw [Nat.div_eq_of_lt (hw.trans_lt hv)]
    have := hl.two_le
    omega
  have hm : ¬l ∣ d := by
    intro h
    have hh := hd.of_dvd (dvd_mul_left l (l ^ (N + 1)))
    exact hl.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  rw [ite_eq_right hne,cap]
  have ht : (1 : ℕ) ∈ Ioc 0 (N+1) := mem_Ioc.mpr ⟨by omega,by omega⟩
  apply le_trans _ (single_le_sum (f := fun e => if active k d (l^e) then 1 else (0 : ℕ))
    (fun _ _ => Nat.zero_le _) ht)
  simp [active,hn,hm]

theorem even (hk : 0 < k) (hd : 2 * top k ∣ d) : ShiftEven.allowed k d 0 := by
  have h := (span hk).1
  have ht : 0 + d ≡ 0 [MOD 2 * top k] := by simpa using Nat.modEq_zero_iff_dvd.mpr hd
  have hu := ht.of_dvd (dvd_mul_left (top k) 2)
  have hv : 2 ^ Nat.log 2 k ∣ top k := pow_dvd_pow 2 (Nat.le_succ _)
  have ha := hu.of_dvd hv
  refine ⟨0,by omega,?_,(ShiftPeak.congr hu (by omega) k).symm,
    (ShiftPeak.congr ht (by omega) k).symm⟩
  rw [ShiftRatio.read 0 k d Nat.prime_two,score]
  apply sum_eq_zero
  intro e he
  rw [ShiftPulse.diff,ShiftPeak.congr (ha.of_dvd (pow_dvd_pow 2 (mem_Ioc.mp he).2)) (by positivity),
    sub_self]

theorem realize (hk : 0 < k) (hd : k ≤ d) (hl : Nat.Prime l) (ho : Odd l)
    (he : 2 * top k ∣ d) (ht : 1 ≤ limit k d l)
    (hs : ∀ p ∈ s, Nat.Prime p) (H : ℕ) :
    ∃ n, H ≤ n ∧ loss (n + d) k = l * loss n k ∧
      ∀ p ∈ s, ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i := by
  let S := insert l (s ∪ (allowance k d).primeFactors)
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hh
    · exact hl
    rcases mem_union.mp hh with h|h
    · exact hs p h
    · exact Nat.prime_of_mem_primeFactors h
  have hsub : (allowance k d).primeFactors ⊆ S :=
    fun p hp => mem_insert_of_mem (mem_union_right _ hp)
  let w := fun p : ℕ => if p = l then (1 : ℤ) else 0
  have hw (p : ℕ) (_hp : p ∈ S) : ShiftSpec.permitted k d p (w p) := by
    unfold ShiftSpec.permitted w
    split
    · rename_i h
      rw [ite_eq_right (by obtain ⟨t,hh⟩ := ho; omega : p ≠ l)]
      exact even hk he
    · by_cases h : p = l
      · rw [ite_eq_left h,h,abs_one]
        exact_mod_cast ht
      · simp [h]
  have h₀ (p : ℕ) (_ : p.Prime) (hp : p ∉ S) : w p = 0 :=
    ite_eq_right (fun he => hp (mem_insert.mpr (Or.inl he)))
  obtain ⟨n,hn,hv,hr⟩ := (ShiftSpec.all hk hd hS hsub w H).mpr ⟨hw,h₀⟩
  refine ⟨n,hn,?_,fun p hp => hr p (mem_insert_of_mem (mem_union_left _ hp))⟩
  refine Nat.eq_of_factorization_eq (loss_pos _ _).ne' (Nat.mul_pos hl.pos (loss_pos _ _)).ne' ?_
  intro p
  by_cases hp : p.Prime
  · have h := hv p hp
    unfold amount w at h
    rw [Nat.factorization_mul hl.ne_zero (loss_pos _ _).ne',Finsupp.add_apply]
    by_cases he : p = l
    · subst p
      rw [hl.factorization_self]
      simp only [ite_true] at h
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (fun ht => he ((Nat.prime_dvd_prime_iff_eq hp hl).mp ht))]
      rw [ite_eq_right he] at h
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos677.ShiftUnit
