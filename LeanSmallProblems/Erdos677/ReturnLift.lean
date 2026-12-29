module

public import LeanSmallProblems.Erdos677.ReturnTrace
public import LeanSmallProblems.Erdos677.QuotientExclude

/-!
# 保留任意多项真实公因数的严格增长询问

同时保持全部损耗相位、指定精度下的投影、有限范围内的实际最大公因数。
一个足够大的素数因子使新间距在全部起点不取等。
-/

@[expose] public section
namespace Erdos677.ReturnLift
open Period ReturnTrace ShiftRatio

variable {x k d K Q W : ℕ}

theorem bounded (hx : x ≤ W) (hk : k ≤ K) : lcmInterval x k ∣ Nat.lcmUpto (W + K) := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hi
  exact Cross.upto (by omega : 0 < i) (hr.trans (Nat.add_le_add hx hk))

/-- 一次选出间距，全部长度和早段可以共用。 -/
theorem lift (hd : 0 < d) (hQ : 0 < Q) (K W N : ℕ) :
    ∃ e, N ≤ e ∧ 4 * (W + K) ≤ e ∧ e ≡ d [MOD Q] ∧
    ∀ k, 2 ≤ k → k ≤ K →
      (∀ x, lcmInterval (x + e) k ≠ lcmInterval x k) ∧
      (∀ x, loss (x + e) k = loss (x + d) k) ∧
      (∀ x, (lcmInterval (x + e) k).gcd Q = (lcmInterval (x + d) k).gcd Q) ∧
      (∀ x ≤ W, (lcmInterval x k).gcd (lcmInterval (x + e) k) =
        (lcmInterval x k).gcd (lcmInterval (x + d) k)) ∧
      allowance k e = allowance k d := by
  let R := Q * Nat.lcmUpto (W + K)
  obtain ⟨p,hp,hl,hr⟩ := Nat.exists_prime_gt_modEq_one
    (N + 4 * (W + K) + Nat.lcmUpto K * d) (show R ≠ 0 from (Nat.mul_pos hQ
      (Nat.lcmUpto_pos _)).ne')
  let e := d * p
  have he : p ≤ e := Nat.le_mul_of_pos_left p hd
  have hm : e ≡ d [MOD R] := by simpa only [mul_one] using hr.mul_left d
  have hq := hm.of_dvd (dvd_mul_right Q _)
  have hu := hm.of_dvd (dvd_mul_left (Nat.lcmUpto (W+K)) Q)
  refine ⟨e,by omega,by omega,hq,?_⟩
  intro k hk hk'
  have hk₀ : 0 < k := by omega
  have ht := hu.of_dvd (Nat.lcmUpto_dvd_lcmUpto (by omega : k-1 ≤ W+K))
  have hc : QuotientExclude.blocked k e := by
    refine ⟨p,hp,.inl ⟨dvd_mul_left p d,?_⟩⟩
    have hs : Nat.lcmUpto k ≤ Nat.lcmUpto K :=
      Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.lcmUpto_dvd_lcmUpto hk')
    rw [sq,show e = d*p from rfl,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d hs).trans (by omega))
  refine ⟨QuotientExclude.exclude hk (by omega) hc,
    fun x => periodic (ht.add_left x),
    fun x => ReturnClass.project hk₀ hQ (hq.add_left x),?_,
    ReturnRate.periodic_max hk₀ (by omega) hd ht⟩
  intro x hx
  rw [Nat.gcd_comm,Nat.gcd_comm (lcmInterval x k)]
  exact ReturnClass.project hk₀ (lcmInterval_pos _ _) ((hu.of_dvd (bounded hx hk')).add_left x)

/-- 同一间距在指定范围内先全部严格增长，随后第一次不增长已是严格下降。 -/
theorem strict_cut (hk : 2 ≤ k) (hd : 0 < d) (ha : 1 < allowance k d)
    (hQ : 0 < Q) (W N : ℕ) :
    ∃ e z, N ≤ e ∧ k ≤ e ∧ e ≡ d [MOD Q] ∧
      (∀ x ≤ W, (lcmInterval x k).gcd (lcmInterval (x + e) k) =
        (lcmInterval x k).gcd (lcmInterval (x + d) k)) ∧
      (∀ x, lcmInterval (x + e) k ≠ lcmInterval x k) ∧ W < z ∧
      (∀ x < z, lcmInterval x k < lcmInterval (x + e) k) ∧
      lcmInterval (z + e) k < lcmInterval z k := by
  obtain ⟨e,hn,hw,he,hh⟩ := lift hd hQ k W N
  obtain ⟨hc,_,_,hg,hb⟩ := hh k hk le_rfl
  obtain ⟨z,hz,hl,hu⟩ := cut (by omega : 0 < k) (by omega : k ≤ e) (hb.symm ▸ ha) hw
  exact ⟨e,z,hn,by omega,he,hg,hc,hz,hu,lt_of_le_of_ne hl (hc z)⟩

end Erdos677.ReturnLift
