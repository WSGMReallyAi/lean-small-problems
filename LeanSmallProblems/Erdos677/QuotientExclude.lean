module

public import LeanSmallProblems.Erdos677.QuotientGap
public import LeanSmallProblems.Erdos677.QuotientLists

/-!
# 仅依赖 k 与 d 的排除族

若 d 含素因子 p 且 p² ≥ Lₖ d，或含素数幂 q 且 q² ≥ Lₖ² d，
则所有周期类的有限除数表都没有公共起点。
-/

@[expose] public section
namespace Erdos677.QuotientExclude
open Finset Period QuotientGap

variable {n k d q p e : ℕ}

theorem loss (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k) :
    0 < coef (n+d) n k - coef n (n+d) k ∧
      k * (coef (n+d) n k - coef n (n+d) k) < Nat.lcmUpto k := by
  have hb := Period.strict (by omega) (by omega) hc
  have ht := allocation (by omega) hd (one_dvd d) n
  have hu := Nat.le_of_dvd (Nat.lcmUpto_pos k)
    ((Nat.mul_dvd_mul_right (Nat.dvd_lcm_right _ k) (coef (n+d) n k)).trans ht)
  refine ⟨Nat.sub_pos_of_lt hb,lt_of_lt_of_le ?_ hu⟩
  have ha := coef_pos n (n+d) k
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem power (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hp : p.Prime) (hq : p ^ e ∣ d) :
    (p ^ e)^2 < (Nat.lcmUpto k)^2 * d := by
  obtain ⟨y,hy,ht⟩ := QuotientSquare.choose hp (by omega : 0 < k) e n
  have hu := packed hk hd hc hq hy ht
  obtain ⟨ha,hb⟩ := loss hk hd hc
  rw [← mul_assoc,mul_comm ((p^e).gcd _ ) ((p^e).gcd k)] at hu
  apply hu.trans_le
  rw [sq (Nat.lcmUpto k)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul
    (Nat.le_of_dvd (by omega : 0 < k) (Nat.gcd_dvd_right _ _))
    (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _))).trans hb.le))

theorem prime (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hp : p.Prime) (hq : p ∣ d) : p ^ 2 < Nat.lcmUpto k * d := by
  obtain ⟨ha,hb⟩ := loss hk hd hc
  have hd' : k < d := lt_of_le_of_ne hd (by
    rintro rfl
    exact erdos_677_boundary k (by omega) n hc)
  by_cases hs : p ∣ k
  · have hk' := Nat.le_of_dvd (by omega : 0 < k) hs
    have hh := Nat.le_of_dvd (Nat.lcmUpto_pos k) (Cross.upto hp.pos hk')
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_left (hk'.trans_lt hd') hp.pos).trans_le
      (Nat.mul_le_mul_right _ hh)
  by_cases ht : p ∣ coef (n+d) n k - coef n (n+d) k
  · have hh := (Nat.le_of_dvd ha ht).trans_lt
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans_lt hb)
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_right hh hp.pos).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hq))
  obtain ⟨y,hy,h⟩ := QuotientSquare.choose hp (by omega : 0 < k) 1 n
  rw [pow_one] at h
  simpa only [(hp.coprime_iff_not_dvd.mpr hs).gcd_eq_one,
    (hp.coprime_iff_not_dvd.mpr ht).gcd_eq_one,one_mul] using packed hk hd hc hq hy h

def blocked (k d : ℕ) :=
  ∃ p, p.Prime ∧ ((p ∣ d ∧ Nat.lcmUpto k * d ≤ p ^ 2) ∨
    ∃ e, p ^ e ∣ d ∧ (Nat.lcmUpto k)^2 * d ≤ (p ^ e)^2)

theorem exclude (hk : 2 ≤ k) (hd : k ≤ d) (h : blocked k d) (n : ℕ) :
    lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro hc
  obtain ⟨p,hp,⟨hq,hu⟩|⟨e,hq,hu⟩⟩ := h
  · exact (prime hk hd hc hp hq).not_ge hu
  exact (power hk hd hc hp hq).not_ge hu

theorem empty (hk : 2 ≤ k) (hd : k ≤ d) (h : blocked k d) (a : ℕ) :
    QuotientLists.starts k d a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun n hn => exclude hk hd h n ((QuotientLists.exact (by omega) hd).mp hn).2

end Erdos677.QuotientExclude
