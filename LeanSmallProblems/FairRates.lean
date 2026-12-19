module

public import LeanSmallProblems.FairDemandCut

/-! Counting two disjoint payment options at an arbitrary repair rate. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k c b : ℕ}

/-- At rate c and stock c+b, both the desired piece and the
claimant's package have to exceed the repair budget. -/
theorem rate_obstruction (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (hc : 0 < c) (test : Substitutes u ∅ c b)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ s d : ℕ, 0 < s ∧ 0 < d ∧ s + d + k + Nat.card I ≤ Nat.card G + 2 ∧
      k + s < c * s + max b 1 ∧ k + s < c * d + max b 2 := by
  obtain ⟨F,M,h,i,_,all⟩ := least_conflicts hu hk no
  obtain ⟨q,A,cl⟩ := failed_claim hu (h.row i).bad
  obtain ⟨cost,_,first,second⟩ := all q A cl
  have := fail_large hu (h.row i).bad
  have := cl.2.2.1
  have pos := (h.row q).pays hu (quota_zero (hu q) hk) ((h.row i).base q)
  refine ⟨A.ncard,(M i q).ncard,by omega,pos,cost,?_,?_⟩
  · by_contra! le
    obtain ⟨x,_,g⟩ := first c (max b 1) hc (le_max_right _ _) le
    exact (g.down (le_max_left _ _)).mem test
  by_contra! le
  obtain ⟨x,_,g⟩ := second c (max b 2) hc (le_max_right _ _) le
  exact (g.down (le_max_left _ _)).mem test

/-- Only one party needs to accept the replacement. If b = 1,
the surplus guarantee is 3k - 3. -/
theorem pair_compensation (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (hb : 1 ≤ b) (test : Substitutes u ∅ 2 b)
    (m : Nat.card G + 2 * b < Nat.card I + 3 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨s,d,_,_,cost,a,z⟩ := rate_obstruction hu hk (by omega) test no
  omega

theorem ten_compensation (hu : ∀ l, StrictMono (u l))
    (m : Nat.card G ≤ Nat.card I + 10) (test : Substitutes u ∅ 2 2) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  pair_compensation hu (by omega) (by omega) test (by omega)

omit [Finite I] [Finite G] [Nonempty I] in
/-- A formulation testing only stocks of a fixed size and exchanges
of exactly c goods. -/
theorem substitutes_of_fixed (u : I → Set G → R) (H : Set G) (c b : ℕ)
    (test : ∀ i j, i ≠ j → ∀ P Q : Set G, ∀ x ∈ P ∩ Q, x ∉ H → ∀ S : Set G,
      Disjoint P S → Disjoint Q S → S.ncard = c + b →
      ∃ U ⊆ S, U.ncard = c ∧
        (u i P ≤ u i ((P \ {x}) ∪ U) ∨ u j Q ≤ u j ((Q \ {x}) ∪ U))) :
    Substitutes u H c b := by
  intro i j ne P Q x mem off S a d size
  obtain ⟨T,t,_,cnt⟩ := exists_subset_ncard_eq size
  obtain ⟨U,p,z,h|h⟩ := test i j ne P Q x mem off T (a.mono_right t) (d.mono_right t) cnt
  · exact .inl ⟨U,p.trans t,z.le,h⟩
  exact .inr ⟨U,p.trans t,z.le,h⟩

end FairMany
