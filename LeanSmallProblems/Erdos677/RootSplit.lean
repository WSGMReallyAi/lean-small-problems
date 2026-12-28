module

public import LeanSmallProblems.Erdos677.ContactFactors
public import LeanSmallProblems.Erdos677.RootRunge

/-!
# 周期方向的次数二分

若次数分离失败，存在 s > 1 同时整除 k 和两个互素系数的全部素数指数。
于是两个系数都是 s 次幂。取根余式法处理这一整族。
-/

@[expose] public section
namespace Erdos677.RootSplit
open Finset Period ContactInfinity
noncomputable section

variable {A B k e s : ℕ}

lemma extract (ha : 0 < A) (hc : A.Coprime B)
    (hd : ∀ p : ℕ, p.Prime → s ∣ A.factorization p - B.factorization p) :
    ∃ a : ℕ, A = a ^ s := by
  refine ⟨∏ p : ↥A.primeFactors, p.val ^ (A.factorization p.val / s),?_⟩
  rw [← prod_pow]
  apply (Nat.prod_primeFactors_coe_pow_factorization ha.ne').trans
  refine prod_congr rfl fun p _ => ?_
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq : ¬p.val ∣ B := by
    intro h
    have hh := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors p.property) h
    rw [hc.gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have h := hd p.val hp
  rw [Nat.factorization_eq_zero_of_not_dvd hq,Nat.sub_zero] at h
  rw [← pow_mul,Nat.div_mul_cancel h]

lemma remove (hk : 0 < k) {v : ℕ} (hd : k ∣ e * v) :
    k / k.gcd e ∣ v := by
  have hg : 0 < k.gcd e := Nat.gcd_pos_of_pos_left _ hk
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left hg.ne').mp
  rwa [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem powers (hk : 0 < k) (ha : 0 < A) (hb : 0 < B) (hc : A.Coprime B)
    (hn : ¬separates k A B k) :
    ∃ s a b : ℕ, 1 < s ∧ s ∣ k ∧ A = a ^ s ∧ B = b ^ s := by
  unfold separates at hn
  push Not at hn
  obtain ⟨e,he,hl,hp⟩ := hn
  let s := k / k.gcd e
  have hs : 1 < s := by
    have ht : s * k.gcd e = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hu := Nat.gcd_le_right k he
    by_contra! h
    have := Nat.mul_le_mul_right (k.gcd e) h
    omega
  obtain ⟨a,ea⟩ := extract (s := s) ha hc (fun p h => remove hk (hp p h).2)
  obtain ⟨b,eb⟩ := extract (s := s) hb hc.symm (fun p h => remove hk (hp p h).1)
  exact ⟨s,a,b,hs,Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _),ea,eb⟩

theorem bounded (hk : 0 < k) (ha : 0 < A) (hab : A < B) (hc : A.Coprime B)
    (hn : ¬separates k A B k) :
    ∃ H : ℕ, ∀ m n, 0 < m → n ≤ m → prodI m k * A = prodI n k * B → m ≤ H := by
  obtain ⟨s,a,b,hs,hd,rfl,rfl⟩ := powers hk ha (ha.trans hab) hc hn
  have hp : 0 < a := Nat.pos_of_ne_zero (by
    intro hx
    rw [hx,zero_pow (by omega : s ≠ 0)] at ha
    omega)
  have hq : a < b := lt_of_not_ge (fun h => hab.not_ge (Nat.pow_le_pow_left h s))
  exact RootRunge.bounded hs hp hq hk hd

/-- 所有实际反例，若超过同一门槛，周期方向一定通过满次数检验。 -/
theorem beyond (hk : 0 < k) :
    ∃ H : ℕ, ∀ n d, k ≤ d → lcmInterval (n + d) k = lcmInterval n k → H < n + d →
      separates k (coef n (n + d) k) (coef (n + d) n k) k := by
  let I := Ioc 0 (Nat.lcmUpto k)
  have get (x : ↥(I ×ˢ I)) : ∃ H : ℕ, x.val.1 < x.val.2 → x.val.1.Coprime x.val.2 →
      ¬separates k x.val.1 x.val.2 k →
      ∀ m n, 0 < m → n ≤ m → prodI m k * x.val.1 = prodI n k * x.val.2 → m ≤ H := by
    obtain ⟨⟨a,b⟩,hx⟩ := x
    dsimp
    by_cases h : a < b ∧ a.Coprime b ∧ ¬separates k a b k
    · have hp := (mem_Ioc.mp (mem_product.mp hx).1).1
      obtain ⟨H,hH⟩ := bounded hk hp h.1 h.2.1 h.2.2
      exact ⟨H,fun _ _ _ => hH⟩
    exact ⟨0,fun u v w => (h ⟨u,v,w⟩).elim⟩
  choose f hf using get
  refine ⟨univ.sup f,fun n d hd he hh => ?_⟩
  have ha := Period.strict hk (by omega) he
  have hb := Nat.le_of_dvd (Nat.lcmUpto_pos _) (ContactFactors.period_dvd hk hd n)
  let x : ↥(I ×ˢ I) := ⟨(coef n (n + d) k,coef (n + d) n k),mem_product.mpr
    ⟨mem_Ioc.mpr ⟨coef_pos ..,ha.le.trans hb⟩,mem_Ioc.mpr ⟨coef_pos ..,hb⟩⟩⟩
  by_contra hn
  have hh' := hf x ha (Period.coprime ..) hn (n + d) n (by omega) (by omega)
    ((exact_ratio ..).mp he)
  exact hh.not_ge (hh'.trans (le_sup (f := f) (mem_univ x)))

end
end Erdos677.RootSplit
