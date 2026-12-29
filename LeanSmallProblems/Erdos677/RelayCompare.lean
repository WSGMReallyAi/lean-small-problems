module

public import LeanSmallProblems.Erdos677.RelayRange

/-!
# 两种素数名单的包含判据

在每个位置上用整除证书传递一个失配素数。一步乘积的差额所能
提供的失配素数，都已出现在跨段距离中。
-/

@[expose] public section
namespace Erdos677.RelayCompare
open Finset ShiftPeak RelayDepth Period

variable {a k d p F J : ℕ}

theorem visible (h : ¬agree a k d p) :
    p ∣ lcmInterval a k ∨ p ∣ lcmInterval (a + d) k := by
  by_contra! hh
  exact h ((Nat.factorization_eq_zero_of_not_dvd hh.1).trans
    (Nat.factorization_eq_zero_of_not_dvd hh.2).symm)

def certificate {p : ℕ} (a k F J : ℕ) := ∀ x ∈ Ioc a (a+k), ∃ c m : ℕ,
  x.gcd J ∣ c * F ^ m ∧ ¬ p ∣ c

theorem term (hp : p.Prime) (hj : p ∣ J) (ha : p ∣ lcmInterval a k)
    (hc : certificate (p := p) a k F J) : p ∣ F := by
  obtain ⟨x,hx,hu⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (by rwa [pow_one] : p ^ 1 ∣ lcmInterval a k)
  rw [pow_one] at hu
  obtain ⟨c,m,hd,hn⟩ := hc x hx
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ((Nat.dvd_gcd hu hj).trans hd)).resolve_left hn)

theorem transfer (hp : p.Prime) (hj : p ∣ J) (h : ¬agree a k d p)
    (hc : certificate (p := p) a k F J) (hc' : certificate (p := p) (a + d) k F J) :
    p ∣ F :=
  (visible h).elim (fun ha => term hp hj ha hc) (fun hb => term hp hj hb hc')

theorem difference (hk : 0 < k) (hd : k ≤ d) (hp : p.Prime)
    (he : loss (a + d) k * prodI a k ≡ loss a k * prodI (a + d) k [MOD p])
    (h : ¬agree a k d p) : p ∣ cross k d := by
  by_cases hs : p ≤ k
  · exact ((Cross.upto hp.pos (show p ≤ 2*k-1 by omega)).trans
      (Signal.base_dvd (d-k) (2*k-1)))
  have hn (x : ℕ) : ¬ p ∣ loss x k := by
    intro hv
    have := hp.dvd_factorial.mp (hv.trans (Alignment.loss_dvd hk x))
    omega
  rw [← recover,← recover] at he
  have hh := he.dvd_iff (dvd_refl p)
  simp only [hp.dvd_mul,hn,false_or] at hh
  have ha : p ∣ lcmInterval a k := (visible h).elim id hh.mpr
  exact (Nat.dvd_gcd ha (hh.mp ha)).trans (shared hk hd a)

end Erdos677.RelayCompare
