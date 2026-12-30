module

public import MovingPenalty
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Int.NatPrime

/-! Connect the abstract marked-prime penalty to the actual integral
polynomial value. If N divides A, and all roots beta are algebraic
integers, then x=a*M/N can have a nonunit root difference only above
a prime dividing a*A. Its total prime cost is exactly the logarithm
of the radical of |a*A|. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith

open NumberField Finset Function

def primeDivisorEmbedding (n : ℕ) : ↥n.primeFactors ↪ Nat.Primes :=
  ⟨fun p => ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩,
   fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩

noncomputable def primeDivisorSet (n : ℕ) : Finset Nat.Primes :=
  n.primeFactors.attach.map (primeDivisorEmbedding n)

theorem mem_primeDivisorSet_iff {n : ℕ} (hn : n ≠ 0) (p : Nat.Primes) :
    p ∈ primeDivisorSet n ↔ p.val ∣ n := by
  classical
  unfold primeDivisorSet
  constructor
  · intro hp
    obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hp
    have hv : q.val = p.val := congrArg (fun z : Nat.Primes => z.val) hq
    exact hv ▸ (Nat.mem_primeFactors.mp q.property).2.1
  · intro h
    let q : ↥n.primeFactors := ⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property,h,hn⟩⟩
    refine Finset.mem_map.mpr ⟨q, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

theorem log_radical_eq_primeDivisorSet_sum (n : ℕ) :
    Real.log ((n.primeFactors.prod id : ℕ) : ℝ) =
      ∑ p ∈ primeDivisorSet n, Real.log (p.val : ℝ) := by
  classical
  unfold primeDivisorSet
  rw [Finset.sum_map]
  change Real.log ((n.primeFactors.prod id : ℕ) : ℝ) =
    ∑ j ∈ n.primeFactors.attach, Real.log (j.val : ℝ)
  rw [Finset.sum_attach n.primeFactors (fun j : ℕ => Real.log (j : ℝ)), Nat.cast_prod, Real.log_prod]
  · rfl
  · intro j hj
    exact_mod_cast (Nat.prime_of_mem_primeFactors hj).ne_zero

variable {K : Type} [Field K] [NumberField K]

theorem FinPlace.int_abv_eq_one_of_not_dvd (v : FinPlace K) (n : ℤ)
    (h : ¬ (v.resPrime.val : ℤ) ∣ n) : v.abv (n : K) = 1 := by
  have h' : (n : 𝓞 K) ∉ v.asIdeal := fun hm => h ((v.intCast_mem n).mp hm)
  have := (v.abv_eq_one_iff (n : 𝓞 K)).mpr h'
  simpa using this

theorem FinPlace.root_diff_unit_of_good_prime {I : Type} [Fintype I]
    (v : FinPlace K) (a M N A : ℤ) (d : ℕ) (x : K) (beta : I → K)
    (hN : N ∣ A) (hx : x = (a : K) * (M : K) / (N : K))
    (hint : ∀ j, IsIntegral ℤ (beta j))
    (hprod : ∏ j, (x-beta j) = (a : K) ^ (d-1) * (A : K) / (N : K) ^ (d+1))
    (hgood : ¬ (v.resPrime.val : ℤ) ∣ a*A) (j : I) :
    v.abv (x-beta j) = 1 := by
  classical
  have ha : ¬ (v.resPrime.val : ℤ) ∣ a := fun ha => hgood (dvd_mul_of_dvd_left ha A)
  have hA : ¬ (v.resPrime.val : ℤ) ∣ A := fun hA => hgood (dvd_mul_of_dvd_right hA a)
  have hN' : ¬ (v.resPrime.val : ℤ) ∣ N := fun hN' => hA (hN'.trans hN)
  have ha1 := v.int_abv_eq_one_of_not_dvd a ha
  have hA1 := v.int_abv_eq_one_of_not_dvd A hA
  have hN1 := v.int_abv_eq_one_of_not_dvd N hN'
  have hx1 : v.abv x ≤ 1 := by
    rw [hx, map_div₀, map_mul, ha1, hN1, one_mul, div_one]
    simpa using v.abv_le_one (M : 𝓞 K)
  have ht1 (i : I) : v.abv (x-beta i) ≤ 1 := by
    have h := v.isNonarchimedean x (-beta i)
    rw [← sub_eq_add_neg, AbsoluteValue.map_neg] at h
    exact h.trans (max_le hx1 (abv_le_one_of_isIntegral v.isNonarchimedean (hint i)))
  have hprod1 : ∏ i, v.abv (x-beta i) = 1 := by
    rw [← map_prod, hprod, map_div₀, map_mul, map_pow, map_pow, ha1, hA1, hN1]
    simp
  have hge : 1 ≤ v.abv (x-beta j) := by
    have hh := Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun i => v.abv (x-beta i)) (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))
      (fun i _ => v.abv.nonneg _) (fun i _ _ => ht1 i)
    rw [hprod1, Finset.prod_singleton] at hh
    exact hh
  exact le_antisymm (ht1 j) hge

theorem FinPlace.root_diff_nonunit_prime_marked {I : Type} [Fintype I]
    (v : FinPlace K) (a M N A : ℤ) (d : ℕ) (x : K) (beta : I → K)
    (hAa : a*A ≠ 0) (hN : N ∣ A) (hx : x = (a : K) * (M : K) / (N : K))
    (hint : ∀ j, IsIntegral ℤ (beta j))
    (hprod : ∏ j, (x-beta j) = (a : K) ^ (d-1) * (A : K) / (N : K) ^ (d+1))
    {j : I} (h : v.abv (x-beta j) ≠ 1) :
    v.resPrime ∈ primeDivisorSet (a*A).natAbs := by
  apply (mem_primeDivisorSet_iff (Int.natAbs_ne_zero.mpr hAa) v.resPrime).mpr
  by_contra hp
  apply h (v.root_diff_unit_of_good_prime a M N A d x beta hN hx hint hprod ?_ j)
  intro hd
  apply hp
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)

#print axioms mem_primeDivisorSet_iff
#print axioms log_radical_eq_primeDivisorSet_sum
#print axioms FinPlace.root_diff_unit_of_good_prime
#print axioms FinPlace.root_diff_nonunit_prime_marked

end OAI.NumberTheory.Transcendence.Arith
