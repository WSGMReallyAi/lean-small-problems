module

public import LeanSmallProblems.Erdos677.ReturnGap

/-!
# 任意余数类里的完整覆盖

在模 Q 的起点类中寻找一个窗口，使它的最小公倍数被给定 G 整除。
充要条件只看 G 与 Q 的公因数。可给起点任意下界。
-/

@[expose] public section
namespace Erdos677.ReturnClass
open Finset ShiftPeak

variable {k G Q a b x y p i j : ℕ}

theorem project (hk : 0 < k) (hQ : 0 < Q) (hx : x ≡ a [MOD Q]) :
    (lcmInterval x k).gcd Q = (lcmInterval a k).gcd Q := by
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_right _ hQ).ne'
    (Nat.gcd_pos_of_pos_right _ hQ).ne'
  intro p
  by_cases hp : Nat.Prime p
  · rw [Nat.factorization_gcd (lcmInterval_pos _ _).ne' hQ.ne',
      Nat.factorization_gcd (lcmInterval_pos _ _).ne' hQ.ne',Finsupp.inf_apply,
      Finsupp.inf_apply,min_comm,min_comm _ (Q.factorization p)]
    exact RelayHigh.read_cap hp hk (hx.of_dvd (Nat.ordProj_dvd Q p))
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem one (hk : 0 < k) (hp : p.Prime)
    (h : min i j ≤ (lcmInterval b k).factorization p) :
    ∃ n : ℕ, ∀ y, y ≡ n [MOD p ^ max i j] →
      y ≡ b [MOD p ^ j] ∧ i ≤ (lcmInterval y k).factorization p := by
  have ht := (exponent hp hk b _).mpr h
  obtain ⟨z,hz,hv⟩ := (hit (pow_pos hp.pos _)).mp ht
  rw [mem_Ioc] at hz
  obtain ⟨n,hn,hc⟩ : ∃ n, n ≡ b [MOD p^j] ∧ p^i ∣ lcmInterval n k := by
    rcases le_total i j with hij|hji
    · rw [min_eq_left hij] at hv
      exact ⟨b,Nat.ModEq.refl _,hv.trans (dvd_lcmInterval hz.1 hz.2)⟩
    rw [min_eq_right hji] at hv
    let t := (p ^ i - 1) * z
    have hd : p ^ j ∣ t := dvd_mul_of_dvd_right hv _
    refine ⟨b+t,by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left b,?_⟩
    have he : p ^ i ∣ z + t := by
      rw [show z + t = p ^ i * z by
        unfold t
        rw [add_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (pow_pos hp.pos _)]]
      exact dvd_mul_right _ _
    exact he.trans (dvd_lcmInterval (by omega) (by omega))
  refine ⟨n,fun y hy => ⟨(hy.of_dvd (pow_dvd_pow p (le_max_right i j))).trans hn,?_⟩⟩
  rw [← exponent hp hk,ShiftPeak.congr (hy.of_dvd (pow_dvd_pow p (le_max_left i j)))
    (pow_pos hp.pos _) k,exponent hp hk]
  exact (hp.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').mp hc

theorem lift (hk : 0 < k) (hG : 0 < G) (hQ : 0 < Q) (b H : ℕ) :
    (∃ y, H ≤ y ∧ y ≡ b [MOD Q] ∧ G ∣ lcmInterval y k) ↔
      G.gcd Q ∣ lcmInterval b k := by
  constructor
  · rintro ⟨y,_,hy,hd⟩
    exact (Nat.gcd_dvd_gcd_of_dvd_left Q hd).trans
      ((project hk hQ hy).dvd.trans (Nat.gcd_dvd_left _ _))
  intro h
  let S := G.primeFactors ∪ Q.primeFactors
  have hs : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hc : ∀ p ∈ S, ∃ n i : ℕ, ∀ y, y ≡ n [MOD p^i] →
      y ≡ b [MOD p ^ Q.factorization p] ∧
      G.factorization p ≤ (lcmInterval y k).factorization p := by
    intro p hp
    have hu := (Nat.factorization_prime_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hG).ne'
      (lcmInterval_pos _ _).ne').mpr h p (hs p hp)
    rw [Nat.factorization_gcd hG.ne' hQ.ne',Finsupp.inf_apply] at hu
    obtain ⟨n,hn⟩ := one hk (hs _ hp) hu
    exact ⟨n,_,hn⟩
  obtain ⟨y,hy,he⟩ := ShiftGlue.lift hs (fun p y => y ≡ b [MOD p ^ Q.factorization p] ∧
    G.factorization p ≤ (lcmInterval y k).factorization p) hc H
  refine ⟨y,hy,RelayMod.collect hQ (fun p hp => (he p (mem_union_right _ hp)).1),?_⟩
  rw [← Nat.factorization_prime_le_iff_dvd hG.ne' (lcmInterval_pos _ _).ne']
  intro p hp
  by_cases hv : p ∣ G
  · exact (he p (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,hv,hG.ne'⟩))).2
  rw [Nat.factorization_eq_zero_of_not_dvd hv]
  exact Nat.zero_le _

theorem phase (hk : 0 < k) (hG : 0 < G) (b H : ℕ) :
    ∃ y, H ≤ y ∧ y ≡ b [MOD Nat.lcmUpto k] ∧ G ∣ lcmInterval y k :=
  (lift hk hG (Nat.lcmUpto_pos _) b H).mpr
    ((Nat.gcd_dvd_right _ _).trans (Signal.base_dvd _ _))

end Erdos677.ReturnClass
