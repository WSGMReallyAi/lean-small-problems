module

public import LeanSmallProblems.Erdos677.RayModJoin

/-!
# 偏移商两两乘积的公因子

至少两个正偏移时，任意这样的公因子自动无平方因子。
给定素数后，从相应的最高素数幂直接判定它是否整除最大可用模数的提升因子。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {k i l D A B p q : ℕ}

private theorem offset_exact (hi : i ∈ Ioc 0 (k / 2)) :
    (k + 1 - 2*i) * offsetQuot k i = offsetLcm k :=
  Nat.mul_div_cancel' (dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)

private theorem offset_index {w : ℕ} (hp : 0 < w) (hk : w < k)
    (he : w % 2 = (k + 1) % 2) :
    ∃ j ∈ Ioc 0 (k / 2), k + 1 - 2*j = w :=
  ⟨(k + 1-w)/2, mem_Ioc.mpr (by omega), by omega⟩

/-- 若 l² 整除全部两两乘积，取一个商与 l 互素的位置。
它的偏移必须含 l²，故除去一个 l 后仍保持奇偶性，得到另一个合法位置。 -/
theorem pair_squarefree (hk : 4 ≤ k)
    (hd : ∀ i ∈ Ioc 0 (k / 2), ∀ j ∈ Ioc 0 (k / 2), i ≠ j →
      D ∣ offsetQuot k i * offsetQuot k j) :
    Squarefree D := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro l hl hD
  obtain ⟨i,hi,hu⟩ := offset_witness (by omega : 2 ≤ k) hl
  have hc := (hl.coprime_iff_not_dvd.mpr hu).pow_left 2
  rw [sq] at hc
  have hv (j : ℕ) (hj : j ∈ Ioc 0 (k / 2)) (hij : i ≠ j) :
      l*l ∣ offsetQuot k j :=
    hc.dvd_of_dvd_mul_left (hD.trans (hd i hi j hj hij))
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ Ioc 0 (k / 2), i ≠ j := by
    by_cases h : i = 1
    · exact ⟨2,mem_Ioc.mpr (by omega),by omega⟩
    · exact ⟨1,mem_Ioc.mpr (by omega),h⟩
  have hd' : l*l ∣ k + 1 - 2*i := by
    apply hc.dvd_of_dvd_mul_right
    rw [offset_exact hi, ← offset_exact hj]
    exact dvd_mul_of_dvd_right (hv j hj hij) _
  obtain ⟨z,hz⟩ := hd'
  let w := l * z
  have hwi : k + 1 - 2*i = l * w := hz.trans (mul_assoc _ _ _)
  have hi' := mem_Ioc.mp hi
  have hp := Nat.pos_of_mul_pos_left (show 0 < l * w by omega)
  have hw : w < k + 1 - 2*i := by
    rw [hwi]
    exact lt_mul_of_one_lt_left hp hl.one_lt
  have he : w % 2 = (k + 1) % 2 := by
    rw [show (k + 1) % 2 = (k + 1 - 2*i) % 2 by omega, hz]
    unfold w
    rw [Nat.mul_mod, Nat.mul_mod (l*l), Nat.mul_mod l l]
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]
  obtain ⟨s,hs,hse⟩ := offset_index hp (show w < k by omega) he
  have hf := hv s hs (by rintro rfl; omega)
  have hq : offsetQuot k s = l * offsetQuot k i := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 - 2*s by omega)
    rw [offset_exact hs, hse, ← mul_assoc, mul_comm w, ← hwi, offset_exact hi]
  rw [hq] at hf
  exact hu ((Nat.mul_dvd_mul_iff_left hl.pos).mp hf)

theorem pairFactor_iff (hk : 4 ≤ k) :
    pairFactor k D ↔ ∀ i ∈ Ioc 0 (k / 2), ∀ j ∈ Ioc 0 (k / 2), i ≠ j →
      D ∣ offsetQuot k i * offsetQuot k j :=
  ⟨And.right, fun h ↦ ⟨pair_squarefree hk h,h⟩⟩

theorem pairFactor.dvd_offsetLcm (hk : 4 ≤ k) (hd : pairFactor k D) :
    D ∣ offsetLcm k := by
  have h₁ : 1 ∈ Ioc 0 (k / 2) := mem_Ioc.mpr (by omega)
  have h₂ : 2 ∈ Ioc 0 (k / 2) := mem_Ioc.mpr (by omega)
  apply hd.1.isRadical 2
  rw [sq]
  apply (hd.2 1 h₁ 2 h₂ (by decide)).trans
  exact Nat.mul_dvd_mul ((dvd_mul_left _ _).trans (offset_exact h₁).dvd)
    ((dvd_mul_left _ _).trans (offset_exact h₂).dvd)

private theorem offset_peak_iff (hl : l.Prime) (hi : i ∈ Ioc 0 (k / 2)) :
    ¬ l ∣ offsetQuot k i ↔ l ^ (offsetLcm k).factorization l ∣ k + 1 - 2*i := by
  have hq : offsetQuot k i ≠ 0 :=
    right_ne_zero_of_mul ((offset_exact hi).trans_ne (offsetLcm_pos k).ne')
  have hi' := mem_Ioc.mp hi
  have ht : k + 1 - 2*i ∣ offsetLcm k := (dvd_mul_right _ _).trans (offset_exact hi).dvd
  rw [hl.dvd_iff_one_le_factorization hq,
    hl.pow_dvd_iff_le_factorization (by omega : k + 1 - 2*i ≠ 0),
    offsetQuot, Nat.factorization_div ht, Finsupp.tsub_apply]
  omega

/-- 令 m 为偏移最小公倍数中 l 的完整素数幂。这里取与偏移同奇偶的
第二个正 m 倍数。相邻两个这样的倍数相差 lcm(2,m)。 -/
def peakThreshold (k l : ℕ) :=
  let m := l ^ (offsetLcm k).factorization l
  let b := Nat.lcm 2 m
  (if k % 2 = 0 then m else b) + b

/-- 最高层仅有一个位置，当且仅当第二个同奇偶倍数已达区间长度。 -/
theorem prime_pairFactor_iff (hk : 2 ≤ k) (hl : l.Prime) :
    pairFactor k l ↔ k ≤ peakThreshold k l := by
  let m := l ^ (offsetLcm k).factorization l
  let b := Nat.lcm 2 m
  let w := if k % 2 = 0 then m else b
  change pairFactor k l ↔ k ≤ w + b
  have hm : 0 < m := pow_pos hl.pos _
  have hb : 0 < b := Nat.lcm_pos (by decide) hm
  have hw : 0 < w := by unfold w; split <;> assumption
  have hb₂ : 2 ∣ b := Nat.dvd_lcm_left _ _
  have hbm : m ∣ b := Nat.dvd_lcm_right _ _
  have hwm : m ∣ w := by unfold w; split <;> [exact dvd_refl _; exact hbm]
  have hmin (i : ℕ) (hi : i ∈ Ioc 0 (k / 2)) (hu : ¬ l ∣ offsetQuot k i) :
      w ≤ k + 1 - 2*i := by
    have hi' := mem_Ioc.mp hi
    have h := (offset_peak_iff hl hi).mp hu
    apply Nat.le_of_dvd (by omega)
    unfold w
    split
    · exact h
    · exact Nat.lcm_dvd (by omega) h
  obtain ⟨i,hi,hu⟩ := offset_witness hk hl
  have hi' := mem_Ioc.mp hi
  have ht := hmin i hi hu
  have he : w % 2 = (k + 1) % 2 := by
    have hmi : m ∣ k + 1 - 2*i := (offset_peak_iff hl hi).mp hu
    unfold w
    split
    · have : ¬ 2 ∣ m := fun hd ↦ (show ¬ 2 ∣ k + 1 - 2*i by omega) (hd.trans hmi)
      omega
    · omega
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨u,hu,huw⟩ := offset_index hw (by omega : w < k) he
    obtain ⟨v,hv,hvw⟩ := offset_index (Nat.add_pos_left hw b) hlt (by omega)
    have hd := hl.dvd_mul.mp (h.2 u hu v hv (by rintro rfl; omega))
    have hu' := (offset_peak_iff hl hu).mpr (huw ▸ hwm)
    have hv' := (offset_peak_iff hl hv).mpr (hvw ▸ dvd_add hwm hbm)
    exact hv' (hd.resolve_left hu')
  · intro h
    have unique (j : ℕ) (hj : j ∈ Ioc 0 (k / 2)) (hv : ¬ l ∣ offsetQuot k j) :
        k + 1 - 2*j = w := by
      have hj' := mem_Ioc.mp hj
      have ht' := hmin j hj hv
      have hdiv : b ∣ (k + 1 - 2*j) - w :=
        Nat.lcm_dvd (by omega) (Nat.dvd_sub ((offset_peak_iff hl hj).mp hv) hwm)
      by_contra hne
      have := Nat.le_of_dvd (show 0 < (k + 1 - 2*j) - w by omega) hdiv
      omega
    refine ⟨hl.squarefree, ?_⟩
    intro u hu v hv huv
    by_cases h₁ : l ∣ offsetQuot k u
    · exact dvd_mul_of_dvd_left h₁ _
    apply dvd_mul_of_dvd_right
    by_contra h₂
    have := unique u hu h₁
    have := unique v hv h₂
    omega

/-- 最大可用因子的每个素因子只由最高层阈值和两个互素条件决定。 -/
theorem prime_dvd_usableTop_iff (hk : 4 ≤ k) (hl : l.Prime) :
    l ∣ usableTop k A B p q ↔ k ≤ peakThreshold k l ∧
      ¬ l ∣ jointCoeff k A B p q ∧ ¬ l ∣ sqUnit (spanCap k A B p q) k := by
  rw [← usable_iff_dvd_top hk, usable, prime_pairFactor_iff (by omega) hl,
    hl.coprime_iff_not_dvd, hl.coprime_iff_not_dvd]

/-- 直接在偏移最小公倍数的素数支撑上取积，得到最大可用因子。 -/
theorem usableTop_eq_prod (hk : 4 ≤ k) (A B p q : ℕ) :
    usableTop k A B p q =
      ∏ l ∈ (offsetLcm k).primeFactors with k ≤ peakThreshold k l ∧
        ¬ l ∣ jointCoeff k A B p q ∧ ¬ l ∣ sqUnit (spanCap k A B p q) k, l := by
  have hu := (usable_top k A B p q).1
  refine (Nat.prod_primeFactors_of_squarefree hu.1).symm.trans (prod_congr ?_ (fun _ _ ↦ rfl))
  ext l
  rw [Nat.mem_primeFactors, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hl,hd,_⟩
    exact ⟨⟨hl,hd.trans (hu.dvd_offsetLcm hk),(offsetLcm_pos k).ne'⟩,
      (prime_dvd_usableTop_iff hk hl).mp hd⟩
  · rintro ⟨⟨hl,_,_⟩,h⟩
    exact ⟨hl,(prime_dvd_usableTop_iff hk hl).mpr h,hu.1.ne_zero⟩

end Erdos677.Ray
