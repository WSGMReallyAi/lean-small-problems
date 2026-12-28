module

public import LeanSmallProblems.Erdos677.PascalRoom

/-!
# 共同整数在给定素数处的最高幂，如何截断可用进位

若下一个禁止幂与长度相差 w，则所有大于 w 的低层都不能有进位。
反过来，留下的总数从零到上限全部可实现，且可指定一整个同余类。
-/

@[expose] public section
namespace Erdos677.PascalLimit
open Finset PascalPeak PascalRoom ShiftPeak

variable {k p a w e q j n : ℕ}

def depth (k p e : ℕ) := min (Nat.log p k) (Nat.log p (p ^ (e + 1) - k))

def free (k p e : ℕ) := room k p (depth k p e)

theorem shorter (hp : p.Prime) (he : Nat.log p k ≤ e) : k < p ^ (e + 1) :=
  (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
    (Nat.pow_le_pow_right hp.pos (by omega))

theorem forced (hk : q ∣ k + w) (ha : a < w) (hw : w < q) : bit a k q = 0 := by
  have ht : q ∣ k % q + w := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hk
  have hq := Nat.mod_lt k (by omega : 0 < q)
  have hm : k % q + w ≤ q := by
    by_contra! hh
    have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) (Nat.dvd_sub ht (dvd_refl q))
    omega
  rw [bit, Nat.mod_eq_of_lt (by omega : a < q), ite_eq_right (by omega)]

theorem truncate (hp : p.Prime) (he : Nat.log p k ≤ e) (ha : a < p ^ (e + 1) - k) :
    hits a k p (Nat.log p k) = hits a k p (depth k p e) := by
  symm
  apply sum_subset
  · exact fun x hx => mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,
      (mem_Ioc.mp hx).2.trans (min_le_left _ _)⟩
  intro t ht hout
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
  have hlog : Nat.log p (p ^ (e + 1) - k) < t :=
    lt_of_not_ge fun h => hout (mem_Ioc.mpr ⟨hl,le_min hu h⟩)
  apply forced (w := p ^ (e + 1) - k) _ ha
  · exact (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le
      (Nat.pow_le_pow_right hp.pos (by omega))
  · rw [Nat.add_sub_of_le (shorter hp he).le]
    exact pow_dvd_pow p (by omega)

theorem floor (hp : p.Prime)
    (hx : (lcmInterval n k).factorization p = e) : Nat.log p k ≤ e := by
  have h := (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_pos k).ne'
    (lcmInterval_pos n k).ne').mpr (Signal.base_dvd n k) p hp
  rwa [Nat.factorization_lcmUpto k hp,hx] at h

theorem upper (hp : p.Prime) (hk : 0 < k)
    (hx : (lcmInterval n k).factorization p = e) :
    hits n k p (Nat.log p k) ≤ free k p e := by
  have he := floor hp hx
  have h := ((level hp hk).mpr hx).2
  rw [ShiftPulse.read _ _ (pow_pos hp.pos _),Nat.div_eq_of_lt (shorter hp he),
    Nat.mod_eq_of_lt (shorter hp he)] at h
  have h₁ : n % p ^ (e + 1) < p ^ (e + 1) - k := by split at h <;> omega
  have h₂ : n ≡ n % p ^ (e + 1) [MOD p ^ (e + 1)] := by simp [Nat.ModEq]
  rw [keep (h₂.of_dvd (pow_dvd_pow p (by omega : Nat.log p k ≤ e + 1))),
    truncate hp he h₁]
  exact bound hp.pos _ _ _

theorem realize (hp : p.Prime) (hk : 0 < k) (he : Nat.log p k ≤ e)
    (hj : j ≤ free k p e) :
    ∃ b, ∀ n, n ≡ b [MOD p ^ (e + 1)] →
      (lcmInterval n k).factorization p = e ∧ hits n k p (Nat.log p k) = j := by
  obtain ⟨x,hx,hs⟩ := fill hp.two_le hj
  have hx₁ : x < p ^ (Nat.log p k) :=
    hx.trans_le (Nat.pow_le_pow_right hp.pos (min_le_left _ _))
  have hx₂ : x < p ^ (e + 1) - k :=
    hx.trans_le ((Nat.pow_le_pow_right hp.pos (min_le_right _ _)).trans
      (Nat.pow_log_le_self p (Nat.sub_pos_of_lt (shorter hp he)).ne'))
  have hv := Nat.pow_log_le_self p hk.ne'
  have hc : p ^ (Nat.log p k) ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  let b := p ^ e - p ^ (Nat.log p k) + x
  have hb : b < p ^ e ∧ p ^ e ≤ b + k := by unfold b; omega
  have hsmall : b + k < p ^ (e + 1) := by
    unfold b
    rcases eq_or_lt_of_le he with h|h
    · rw [h,Nat.sub_self,zero_add]
      omega
    · have hh : k < p ^ e := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
        (Nat.pow_le_pow_right hp.pos h)
      have hh₂ : p ^ e + p ^ e ≤ p ^ (e + 1) := by
        rw [pow_succ,← mul_two]
        exact Nat.mul_le_mul_left _ hp.two_le
      omega
  have hl : atLevel b k p e := by
    refine ⟨(hit (pow_pos hp.pos e)).mpr ⟨p ^ e,mem_Ioc.mpr hb,dvd_rfl⟩,?_⟩
    rw [ShiftPulse.cnt,Nat.div_eq_of_lt hsmall,zero_tsub]
  have hm : b ≡ x [MOD p ^ (Nat.log p k)] := by
    have h₁ := Nat.dvd_sub (pow_dvd_pow p he) (dvd_refl _)
    simpa [b] using (Nat.modEq_zero_iff_dvd.mpr h₁).add_right x
  refine ⟨b,fun n h => ⟨(level hp hk).mp ?_,?_⟩⟩
  · rw [atLevel,ShiftPeak.congr h (pow_pos hp.pos _) k,
      ShiftPeak.congr (h.of_dvd (pow_dvd_pow p (Nat.le_succ e))) (pow_pos hp.pos _) k]
    exact hl
  · rw [keep ((h.of_dvd (pow_dvd_pow p (by omega : Nat.log p k ≤ e + 1))).trans hm),
      truncate hp he hx₂]
    exact hs

end Erdos677.PascalLimit
