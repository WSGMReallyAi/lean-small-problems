module

public import LeanSmallProblems.Erdos677.RelayRound
public import LeanSmallProblems.Erdos677.PascalTwo

/-!
# 停在早段全值的非碰撞样本

固定早段，晚段的最高差分标号也固定。既检查任意预先指定的素数，
又检查所有跨段距离中的素数。判定能否在任意高处保持早段全覆盖。
-/

@[expose] public section
namespace Erdos677.RelayTrap
open Finset RelayDepth RelayRange RelayFlank RelayRound RelaySweep ShiftPeak
  PascalPeak PascalPack

variable {a k r d p h : ℕ} {S : Finset ℕ}

/-- 全覆盖，并在 S 和随间距而变的全部跨距素数上精确匹配。 -/
def passes (a k d : ℕ) (S : Finset ℕ) :=
  lcmInterval a k ∣ lcmInterval (a + d) k ∧
  ∀ p ∈ S ∪ (cross k d).primeFactors, agree a k d p

theorem still (hk : 0 < k) (hd : k ≤ d) (ha : lcmInterval a k ∣ lcmInterval (a + d) k) :
    retained a k d = lcmInterval a k ∧ common a k d = lcmInterval a k ∧
    RelayBridge.budget a k d ∧ flanks (retained a k d) (a + d) k ∧
    ∀ rs, complete (a + d) k rs → run (retained a k d) rs = retained a k d := by
  have hg : common a k d = lcmInterval a k := Nat.gcd_eq_left ha
  have hc : lcmInterval a k ∣ cross k d :=
    hg.symm.dvd.trans (shared hk hd _)
  have hr : retained a k d = lcmInterval a k := Nat.gcd_eq_left hc
  refine ⟨hr,hg,?_,necessary (by omega) (hr.dvd.trans ha),fun rs hs => ?_⟩
  · unfold RelayBridge.budget
    rw [Nat.gcd_eq_left hc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [sweep hk hd hs,hg,hr]

/-- 晚段与跨距带分离时，二者的共同素数在一个固定的有限集合中。 -/
theorem small (ha : k ≤ a + 1) (hd : k ≤ d) (hp : p.Prime)
    (hc : p ∣ cross k d) (hb : p ∣ lcmInterval (a + d) k) : p ≤ a + 2*k - 1 := by
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (show p ^ 1 ∣ cross k d by simpa using hc)
  obtain ⟨y,hy,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (show p ^ 1 ∣ lcmInterval (a + d) k by simpa using hb)
  rw [mem_Ioc] at hx hy
  rw [pow_one] at h₁ h₂
  exact (Nat.le_of_dvd (by omega : 0 < y-x) (Nat.dvd_sub h₂ h₁)).trans (by omega)

theorem top_in (hk : 0 < r + 1) (hd : r + 1 ≤ d) (hs : passes a (r + 1) d S) :
    top (a + d) r ∈ labels r (lcmInterval a (r + 1)) := by
  have hc : 0 < cross (r + 1) d := lcmInterval_pos _ _
  have hv := shared hk hd a
  rw [Nat.gcd_eq_left hs.1] at hv
  have hf : PascalPeak.budget r ∣ cross (r + 1) d :=
    (Nat.div_dvd_of_dvd (show r + 1 ∣ Nat.lcmUpto (r + 1) from
      Cross.upto hk le_rfl)).trans ((Signal.base_dvd _ _).trans hv)
  exact required (Nat.primeFactors_mono hf hc.ne')
    (fun p hp => Eq.symm (hs.2 p (mem_union_right _ hp)))

/-- 若晚段首项落在跨距带内，则匹配已经使它整除早段。 -/
theorem overlap (ha : a + 1 < k) (hd : k ≤ d) (hs : passes a k d S) :
    a + d + 1 ∣ lcmInterval a k := by
  have hc : 0 < cross k d := lcmInterval_pos _ _
  have ht : a + d + 1 ∣ cross k d := dvd_lcmInterval (by omega) (by omega)
  have hb : a + d + 1 ∣ lcmInterval (a + d) k := dvd_lcmInterval (by omega) (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (by omega : a + d + 1 ≠ 0)
    (lcmInterval_pos _ _).ne']
  intro p hp
  by_cases he : p ∣ a + d + 1
  · have h := hs.2 p (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,he.trans ht,hc.ne'⟩))
    unfold agree at h
    rw [h]
    exact (Nat.factorization_prime_le_iff_dvd (by omega) (lcmInterval_pos _ _).ne').mpr hb p hp
  rw [Nat.factorization_eq_zero_of_not_dvd he]
  exact Nat.zero_le _

theorem high (ha : r + 1 ≤ a + 1) (hh : h ∈ labels r (lcmInterval a (r + 1)))
    (hs : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    ∃ d, r + 1 ≤ d ∧ H ≤ a + d ∧ top (a + d) r = h ∧ passes a (r + 1) d S ∧
      lcmInterval a (r + 1) < lcmInterval (a + d) (r + 1) := by
  let A := lcmInterval a (r + 1)
  let L := Nat.lcmUpto (a + 2 * (r + 1) - 1)
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hp : ∀ p ∈ S ∪ L.primeFactors, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hs p) Nat.prime_of_mem_primeFactors
  have hA : 0 < A := lcmInterval_pos _ _
  obtain ⟨b,hb,hv,hm,_,hd,_⟩ := PascalShare.attach hA (Signal.base_dvd _ _) hh hp
    hA dvd_rfl (H + a + (r + 1) + A)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
  refine ⟨d,by omega,by omega,hv,⟨hd,?_⟩,?_⟩
  · intro p h
    by_cases ht : p ∈ S ∪ L.primeFactors
    · exact Eq.symm (hm _ ht)
    have hc := (mem_union.mp h).resolve_left (fun h => ht (mem_union_left _ h))
    have hv := Nat.prime_of_mem_primeFactors hc
    have hn : ¬ p ∣ lcmInterval (a + d) (r + 1) := by
      intro h'
      have hz := small ha (by omega) hv (Nat.dvd_of_mem_primeFactors hc) h'
      exact ht (mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hv,Cross.upto hv.pos hz,hL.ne'⟩))
    unfold agree
    rw [Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd (fun he => hn (dvd_trans he hd))]
  exact lt_of_lt_of_le (show A < a + d + 1 by omega)
    (Nat.le_of_dvd (lcmInterval_pos _ _) (dvd_lcmInterval (by omega) (by omega)))

theorem unbounded (hs : ∀ p ∈ S, Nat.Prime p) :
    (∀ H, ∃ d, r + 1 ≤ d ∧ H ≤ a + d ∧ top (a + d) r = h ∧ passes a (r + 1) d S ∧
      lcmInterval a (r + 1) < lcmInterval (a + d) (r + 1)) ↔
    r + 1 ≤ a + 1 ∧ h ∈ labels r (lcmInterval a (r + 1)) := by
  refine ⟨fun hz => ?_,fun h => high h.1 h.2 hs⟩
  obtain ⟨d,hd,hl,rfl,he,_⟩ := hz (lcmInterval a (r + 1))
  refine ⟨?_,top_in (Nat.succ_pos r) hd he⟩
  by_contra! h
  have := Nat.le_of_dvd (lcmInterval_pos _ _) (overlap h hd he)
  omega

end Erdos677.RelayTrap
