module

public import LeanSmallProblems.Erdos677.RowFailure

/-!
# Erdős 677 任意指标族的共同因子

固定正整数 x 和任意一族整数 y。要求各因子互素且分别整除 x 和对应的 y。
从有限支撑出发，精确刻画能同时实现的乘积，并按素数幂直接构造。
-/

@[expose] public section
namespace Erdos677.Factors
open Finset

variable {ι : Type*} {x D : ℕ} {y u : ι → ℕ}

structure Fits (x : ℕ) (y u : ι → ℕ) : Prop where
  left : ∀ i, u i ∣ x
  right : ∀ i, u i ∣ y i
  cop : Pairwise fun i j ↦ (u i).Coprime (u j)

theorem Fits.finite (h : Fits x y u) (hx : 0 < x) :
    (Function.mulSupport u).Finite := by
  apply Set.Finite.of_injOn (f := u) _ _ (Set.finite_Icc 1 x)
  · exact fun i _ ↦ ⟨Nat.pos_of_dvd_of_pos (h.left i) hx, Nat.le_of_dvd hx (h.left i)⟩
  · intro i hi j _ he
    by_contra hne
    have hc : (u i).Coprime (u j) := h.cop hne
    rw [← he, Nat.coprime_self] at hc
    exact hi hc

theorem Fits.stable (h : Fits x y u) (hx : 0 < x) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → (∏ i ∈ t, u i) = ∏ᶠ i, u i := by
  refine ⟨(h.finite hx).toFinset, fun t ht ↦ (finprod_eq_prod_of_mulSupport_subset u ?_).symm⟩
  intro i hi
  exact ht ((h.finite hx).mem_toFinset.mpr hi)

theorem Fits.dvd (h : Fits x y u) (hx : 0 < x) {b : ℕ} (hb : ∀ i, u i ∣ b) :
    (∏ᶠ i, u i) ∣ b := by
  obtain ⟨s,hs⟩ := h.stable hx
  rw [← hs s Subset.rfl]
  exact prod_dvd_of_isRelPrime (fun _ _ _ _ hij ↦ Nat.coprime_iff_isRelPrime.mp
    (h.cop hij)) (fun i _ ↦ hb i)

theorem Fits.support_bound (h : Fits x y u) (hx : 0 < x) :
    #(h.finite hx).toFinset ≤ #x.primeFactors := by
  let s := (h.finite hx).toFinset
  have hh (i : ↥s) := Nat.exists_prime_and_dvd
    (show u i.val ≠ 1 from (h.finite hx).mem_toFinset.mp i.property)
  choose p hp hd using hh
  have hm (i : ↥s) : p i ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp i,(hd i).trans (h.left _),hx.ne'⟩
  apply card_le_card_of_injective (f := fun i : ↥s ↦ ⟨p i,hm i⟩)
  intro i j he
  have ep : p i = p j := congrArg Subtype.val he
  by_contra hne
  have hc := h.cop (show i.val ≠ j.val from fun e ↦ hne (Subtype.ext e))
  apply (hp i).not_dvd_one
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd (hd i) (ep.symm ▸ hd j)

private lemma hit {s : Finset ι} {f : ι → ℕ} {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hf : ∀ i ∈ s, f i ≠ 0) (hs : s.lcm f ≠ 0) (hd : p ^ a ∣ s.lcm f) :
    ∃ i ∈ s, p ^ a ∣ f i := by
  rw [hp.pow_dvd_iff_le_factorization hs, Finset.factorization_lcm hf,
    Finset.le_sup_iff (by simpa using ha)] at hd
  obtain ⟨i,hi,h⟩ := hd
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (hf i hi)).mpr h⟩

/-- 固定全部位置。每个最高素数幂只需选一个可容纳它的位置。 -/
theorem range_iff (hx : 0 < x) :
    (∃ u, Fits x y u ∧ (∏ᶠ i, u i) = D) ↔
      D ∣ x ∧ ∀ p ∈ D.primeFactors, ∃ i, p ^ D.factorization p ∣ y i := by
  classical
  constructor
  · rintro ⟨u,h,rfl⟩
    have hd := h.dvd hx h.left
    refine ⟨hd,?_⟩
    obtain ⟨s,hs⟩ := h.stable hx
    rw [← hs s Subset.rfl, ← lcm_eq_prod (f := u) (s := s)
      (fun _ _ _ _ hij ↦ h.cop hij)]
    intro p hp
    obtain ⟨hp,hdp,hn⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i,_,hi⟩ := hit hp (hp.factorization_pos_of_dvd hn hdp)
      (fun j _ ↦ (Nat.pos_of_dvd_of_pos (h.left j) hx).ne') hn
      ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
    exact ⟨i,hi.trans (h.right i)⟩
  · rintro ⟨hd,hh⟩
    have hn := (Nat.pos_of_dvd_of_pos hd hx).ne'
    let P := D.primeFactors
    let Q (p : ↥P) := p.val ^ D.factorization p.val
    choose f hf using fun p : ↥P ↦ hh p.val p.property
    let S (i : ι) := P.attach.filter fun p ↦ f p = i
    let v (i : ι) := ∏ p ∈ S i, Q p
    have cop {p q : ↥P} (hne : p ≠ q) : (Q p).Coprime (Q q) :=
      Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property) (fun h ↦ hne (Subtype.ext h))
    have dv (i : ι) {b : ℕ} (h : ∀ p : ↥P, f p = i → Q p ∣ b) : v i ∣ b :=
      prod_dvd_of_isRelPrime (fun _ _ _ _ he ↦ Nat.coprime_iff_isRelPrime.mp (cop he))
        (fun p hp ↦ h p (mem_filter.mp hp).2)
    refine ⟨v,⟨fun i ↦ dv i ?_,fun i ↦ dv i ?_,?_⟩,?_⟩
    · exact fun p _ ↦ ((Nat.prime_of_mem_primeFactors p.property).pow_dvd_iff_le_factorization
        hn |>.mpr le_rfl).trans hd
    · exact fun p e ↦ e ▸ hf p
    · intro i j hij
      apply Nat.Coprime.prod_left
      intro p hp
      apply Nat.Coprime.prod_right
      intro q hq
      apply cop
      rintro rfl
      exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
    · have hv : Function.mulSupport v ⊆ ↑(P.attach.image f) := by
        intro i hi
        by_contra hn'
        have he : S i = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦
          hn' (mem_image.mpr ⟨p,mem_filter.mp hp⟩)
        exact hi (by simp [v,he])
      rw [finprod_eq_prod_of_mulSupport_subset v hv]
      unfold v S
      rw [prod_fiberwise_of_maps_to (fun p hp ↦ mem_image_of_mem f hp) Q]
      unfold Q
      rw [prod_attach P (fun p ↦ p ^ D.factorization p)]
      exact (Nat.prod_primeFactors_pow_factorization hn).symm

/-- 列集的容量是逐列最大公因数的最小公倍数。 -/
def capacity (x : ℕ) (J : Finset ℕ) := J.lcm (Nat.gcd x)

theorem capacity_dvd (x : ℕ) (J : Finset ℕ) : capacity x J ∣ x :=
  lcm_dvd fun _ _ ↦ Nat.gcd_dvd_left _ _

theorem capacity_iff {J : Finset ℕ} (hx : 0 < x) :
    (∃ v, Fits x (fun j : ↥J ↦ j.val) v ∧ (∏ᶠ i, v i) = D) ↔ D ∣ capacity x J := by
  constructor
  · rintro ⟨u,h,rfl⟩
    exact h.dvd hx fun i ↦ (Nat.dvd_gcd (h.left i) (h.right i)).trans
      (dvd_lcm (f := Nat.gcd x) i.property)
  intro h
  have hd := h.trans (capacity_dvd x J)
  have hn := (Nat.pos_of_dvd_of_pos hd hx).ne'
  refine (range_iff hx).mpr ⟨hd,?_⟩
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨j,hj,hg⟩ := hit (f := Nat.gcd x) (s := J) pp
    (pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
    (fun _ _ ↦ (Nat.gcd_pos_of_pos_left _ hx).ne')
    (Nat.pos_of_dvd_of_pos (capacity_dvd x J) hx).ne'
    (((pp.pow_dvd_iff_le_factorization hn).mpr le_rfl).trans h)
  exact ⟨⟨j,hj⟩,hg.trans (Nat.gcd_dvd_right _ _)⟩

theorem Fits.capacity {J : Finset ℕ} (h : Fits x y u) (hx : 0 < x)
    (hy : ∀ i, u i ≠ 1 → y i ∈ J) : (∏ᶠ i, u i) ∣ Factors.capacity x J := by
  apply h.dvd hx
  intro i
  by_cases he : u i = 1
  · simp [he]
  exact (Nat.dvd_gcd (h.left i) (h.right i)).trans (dvd_lcm (hy i he))

theorem pair_capacity {m n k i x a b : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : a ∈ Ioc n (n + k)) (hb : b ∈ Ioc n (n + k)) :
    capacity x {a,b} ^ 6 ≤ 50 * (Nat.lcmUpto k) ^ 23 * x ^ 5 := by
  have hv : 0 < x := by omega
  let f : Bool → ℕ := fun t ↦ if t then a else b
  obtain ⟨v,h,ev⟩ := (range_iff (y := f) (D := capacity x {a,b}) hv).mpr (by
    refine ⟨capacity_dvd _ _,?_⟩
    intro p hp
    obtain ⟨w,hw,ew⟩ := (capacity_iff (J := {a,b}) hv).mpr
      (dvd_refl (capacity x {a,b}))
    obtain ⟨j,hj⟩ := ((range_iff hv).mp ⟨w,hw,ew⟩).2 p hp
    rcases mem_insert.mp j.property with e | e
    · exact ⟨true, by simpa [f,e] using hj⟩
    · exact ⟨false, by simpa [f,mem_singleton.mp e] using hj⟩)
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool] at ev
  rw [← ev]
  exact Central.pair hk hm hi hx he ha hb (h.left true) (h.right true)
    (h.left false) (h.right false) (h.cop (by decide : true ≠ false))

/-- 对任意指标集，所有非平凡因子可放进两列时保留同一个指数。 -/
theorem Fits.two {m n k i a b : ℕ} (h : Fits x y u) (hk : 2 ≤ k)
    (hm : n + k ≤ m) (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : a ∈ Ioc n (n + k)) (hb : b ∈ Ioc n (n + k))
    (hy : ∀ t, u t ≠ 1 → y t ∈ ({a,b} : Finset ℕ)) :
    (∏ᶠ t, u t) ^ 6 ≤ 50 * (Nat.lcmUpto k) ^ 23 * x ^ 5 :=
  (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (capacity_dvd x _) (by omega))
    (h.capacity (by omega) hy)) _).trans (pair_capacity hk hm hi hx he ha hb)

end Erdos677.Factors
