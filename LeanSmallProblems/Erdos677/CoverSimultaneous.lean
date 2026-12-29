module

public import LeanSmallProblems.Erdos677.CoverLift

/-!
# 先选早段，再允许任意标号和任意支撑在早段上的模数

在同一条同余进程中安排每个小素数多命中一层，再调用任意推迟首次覆盖定理。
-/

@[expose] public section
namespace Erdos677.CoverSimultaneous
open Finset CoverFactors CoverLift PascalPeak ReturnFirst

variable {x y k D p Q G : ℕ}

def high (G k : ℕ) := ∀ p : ℕ, p.Prime → p ∣ G → k < p ^ G.factorization p

lemma prescribe (k : ℕ) (hp : p.Prime) :
    ∃ a n : ℕ, ∀ x, x ≡ a [MOD p ^ n] →
      p ^ Nat.log p k ∣ x ∧ p ^ (Nat.log p k + 1) ∣ x + p ^ Nat.log p k := by
  let e := Nat.log p k
  refine ⟨p ^ e * (p - 1), e + 1, fun x hx => ?_⟩
  have h : p ^ e * (p - 1) + p ^ e = p ^ (e + 1) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos, pow_succ]
  exact ⟨(hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr (dvd_mul_right _ _),
    ((hx.add_right (p ^ e)).dvd_iff dvd_rfl).mpr h.symm.dvd⟩

lemma progression (hk : 0 < k) (hD : 0 < D) :
    ∃ a : ℕ, ∀ x, x ≡ a [MOD (Nat.lcmUpto k * D) ^ 2] →
      Nat.lcmUpto k ∣ x ∧ high (lcmInterval x k) k ∧ D.primeFactors ⊆
        (lcmInterval x k).primeFactors := by
  let L := Nat.lcmUpto k * D
  have hl : 0 < L := Nat.mul_pos (Nat.lcmUpto_pos _) hD
  have hp : ∀ p ∈ L.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨a, _, ha⟩ := ShiftGlue.lift hp
    (fun p x => p ^ Nat.log p k ∣ x ∧ p ^ (Nat.log p k + 1) ∣ x + p ^ Nat.log p k)
    (fun _ h => prescribe k (hp _ h)) 0
  refine ⟨a, fun x hx => ?_⟩
  have ht (p : ℕ) (hm : p ∈ L.primeFactors) :
      p ^ Nat.log p k ∣ x ∧ p ^ (Nat.log p k + 1) ∣ lcmInterval x k := by
    have hd : p ^ Nat.log p k ∣ Nat.lcmUpto k := by
      rw [← Nat.factorization_lcmUpto _ (hp _ hm)]
      exact Nat.ordProj_dvd _ _
    have he : p ^ (Nat.log p k + 1) ∣ L ^ 2 := by
      rw [pow_succ, sq]
      exact mul_dvd_mul (hd.trans (dvd_mul_right _ _)) (Nat.dvd_of_mem_primeFactors hm)
    have hz := hx.of_dvd he
    exact ⟨(hz.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).mpr (ha p hm).1,
      (((hz.add_right _).dvd_iff dvd_rfl).mpr (ha p hm).2).trans
      (dvd_lcmInterval (Nat.lt_add_of_pos_right (pow_pos (hp _ hm).pos _))
        (Nat.add_le_add_left (Nat.pow_log_le_self p hk.ne') _))⟩
  refine ⟨Nat.modEq_zero_iff_dvd.mp (RelayMod.collect (Nat.lcmUpto_pos _) ?_), ?_, ?_⟩
  · intro p hm
    rw [Nat.factorization_lcmUpto _ (Nat.prime_of_mem_primeFactors hm)]
    exact (ht p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hm) D, hl.ne'⟩)).1.modEq_zero_nat
  · intro p hp' hd
    apply (Nat.lt_pow_succ_log_self hp'.one_lt k).trans_le
    apply Nat.pow_le_pow_right hp'.pos
    apply (hp'.pow_dvd_iff_le_factorization (lcmInterval_pos _ _).ne').mp
    by_cases h : p ≤ k
    · exact (ht p (Nat.mem_primeFactors.mpr ⟨hp', dvd_mul_of_dvd_left
        (Cross.upto hp'.pos h) D, hl.ne'⟩)).2
    rw [Nat.log_of_lt (lt_of_not_ge h), pow_one]
    exact hd
  · intro p hm
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hm
    have hv := (ht p (Nat.mem_primeFactors.mpr
      ⟨hp', dvd_mul_of_dvd_right hd _, hl.ne'⟩)).2
    exact Nat.mem_primeFactors.mpr ⟨hp', (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hv,
      (lcmInterval_pos _ _).ne'⟩

theorem choose_start (hk : 2 ≤ k) (hD : 0 < D) (H : ℕ) :
    ∃ x, H ≤ x ∧ top x (k - 1) = budget (k - 1) ∧ high (lcmInterval x k) k ∧
      D.primeFactors ⊆ (lcmInterval x k).primeFactors ∧
      ∀ y, cover x k y → 2 ^ k * lcmInterval x k < lcmInterval y k := by
  obtain ⟨a, ha⟩ := progression (by omega : 0 < k) hD
  obtain ⟨x, hx, he, hv⟩ := initial hk (pow_pos (Nat.mul_pos (Nat.lcmUpto_pos k) hD) 2) a H 2 0
  obtain ⟨hb, hi, hs⟩ := ha x he
  refine ⟨x, hx, ?_, hi, hs, fun y hy => by simpa using hv y hy 0 (Nat.zero_le _)⟩
  rw [← base, top, top, Nat.sub_add_cancel (by omega : 1 ≤ k),
    Period.periodic (hb.modEq_zero_nat.of_dvd (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)))]

theorem both (hk : 0 < k) (hc : high (lcmInterval x k) k) (hd : cover x k y)
    (hQ : 0 < Q) (hs : Q.primeFactors ⊆ (lcmInterval x k).primeFactors) :
    reflects Q (ratio x k y) ∧ reflects Q (mass (lcmInterval x k) y k) := by
  have ha (p : ℕ) (hp : p ∈ Q.primeFactors) := separated
    (Nat.prime_of_mem_primeFactors hp) hk (lcmInterval_pos x k) hd.2
    (hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors (hs hp))).le
  exact ⟨combine hQ fun p hp => product_power hk hd.2
    (Nat.prime_of_mem_primeFactors hp) (ha p hp), combine hQ fun p hp =>
    sum_power (Nat.prime_of_mem_primeFactors hp) (ha p hp)⟩

theorem preserve (hk : 0 < k) (hd : cover x k y) (t : ℕ) :
    cover x k (y + lcmInterval x k * t) ∧
      top (y + lcmInterval x k * t) (k - 1) = top y (k - 1) := by
  have h := shifted (lcmInterval x k) y t
  have hv := ReturnClass.project hk (lcmInterval_pos x k) h
  rw [Nat.gcd_eq_right hd.2] at hv
  refine ⟨⟨hd.1.trans (Nat.le_add_right _ _), Nat.gcd_eq_right_iff_dvd.mp hv⟩, ?_⟩
  rw [top, top, Nat.sub_add_cancel hk, Period.periodic (h.of_dvd
    ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1)).trans (Signal.base_dvd _ _)))]

/-- 两个余数目标可分别命中。这里量词固定同一个早段、同一个首次覆盖。 -/
theorem all_labels (hk : 2 ≤ k) (hD : 0 < D) (H : ℕ) :
    ∃ x, H ≤ x ∧ top x (k - 1) = budget (k - 1) ∧
      D.primeFactors ⊆ (lcmInterval x k).primeFactors ∧
      (∀ y, cover x k y → 2 ^ k * lcmInterval x k < lcmInterval y k) ∧
      ∀ h, h ∣ budget (k - 1) →
      ∃ y, first x k (fun z => top z (k - 1) = h) y ∧
        (∀ t, cover x k (y + lcmInterval x k * t) ∧
          top (y + lcmInterval x k * t) (k - 1) = h) ∧
        ∀ Q, 0 < Q → Q.primeFactors ⊆ (lcmInterval x k).primeFactors →
        ∀ r H', (∃ t, H' ≤ t ∧ ∀ s, ratio x k y s ≡ r [MOD Q] ↔ s ≡ t [MOD Q]) ∧
          (∃ t, H' ≤ t ∧ ∀ s, mass (lcmInterval x k) y k s ≡ r [MOD Q] ↔ s ≡ t [MOD Q]) := by
  obtain ⟨x, hx, ht, hc, hs, hv⟩ := choose_start hk hD H
  refine ⟨x, hx, ht, hs, hv, fun h hh => ?_⟩
  have hk' : 0 < k := by omega
  obtain ⟨y, hy⟩ := (label x).mpr hh
  rw [Nat.sub_add_cancel hk'] at hy
  refine ⟨y, hy, fun t => ?_, fun Q hQ hq r H' => ?_⟩
  · obtain ⟨hd, he⟩ := preserve hk' hy.1 t
    exact ⟨hd, he.trans hy.2.1⟩
  obtain ⟨hp, hm⟩ := both hk' hc hy.1 hQ hq
  exact ⟨unique_class hQ hp r H', unique_class hQ hm r H'⟩

end Erdos677.CoverSimultaneous
