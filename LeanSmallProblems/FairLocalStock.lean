module

public import LeanSmallProblems.FairSafeCore
public import LeanSmallProblems.FairShieldCount

/-! A common restriction on all stocks with no demand above the floors. -/

@[expose] public section
namespace FairMany.Local
open Set Growing Atlas Atlas.Joint

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F : I → Set G} {M : I → I → Set G} {k d : ℕ}

def calm (u : I → Set G → R) (F : I → Set G) (d : ℕ) (P : Set G) :=
  ∀ A ⊆ P, A.ncard = d → Safe u F A

omit [Finite I] [Finite G] in
lemma calm.small {P A : Set G} (p : calm u F d P) (hu : ∀ i, StrictMono (u i))
    (size : d ≤ P.ncard) (a : A ⊆ P) (c : A.ncard ≤ d) : Safe u F A := by
  obtain ⟨B,b,e,n⟩ := exists_subsuperset_card_eq a c size
  exact fun i ↦ ((hu i).monotone b).trans (p B e n i)

variable (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
  (hk : 0 < k) (m : Nat.card G ≤ Nat.card I + k + d)
include h hu hk

omit [Finite I] in
lemma occupied (j l : I) : (M j l).Nonempty :=
  (ncard_pos (by toFinite_tac)).mp ((h.row l).pays hu (quota_zero (hu l) hk) ((h.row j).base l))

include m

omit hk in
/-- In a row needing at most d residual goods, a calm stock of size
d + 1 traps an entire other bundle. That bundle has at least d goods. -/
lemma trapped {j : I} (short : (M j j).ncard ≤ k + d)
    {P : Set G} (p : calm u F d P) (size : P.ncard = d + 1) :
    ∃ l, l ≠ j ∧ M j l ⊆ P ∧ d ≤ (M j l).ncard := by
  have big := fail_large hu (h.row j).bad
  obtain ⟨l,ne,sub⟩ : ∃ l, l ≠ j ∧ M j l ⊆ P := by
    by_contra! none
    have empty : {i ∈ ({j}ᶜ : Set I) | M j i ⊆ P} = ∅ :=
      eq_empty_of_forall_notMem fun i z ↦ none i z.1 z.2
    have sum := ncard_add_ncard_compl ({j} : Set I)
    rw [ncard_singleton] at sum
    have cnt := stock_count (V := P) (k := k) (b := 0) (h.row j).part.1 j {j}ᶜ
      (by simp) (by rw [empty,ncard_empty]) (by omega)
    obtain ⟨A,a,_,c⟩ := exists_subset_ncard_eq cnt
    exact threat (h.row j).base (h.row j).bad (by omega : (M j j).ncard = k + A.ncard)
      (a.trans inter_subset_left) le_rfl
      (p.small hu (by omega) (a.trans inter_subset_right) (by omega))
  refine ⟨l,ne,sub,?_⟩
  by_contra! low
  obtain ⟨A,b,e,c⟩ := exists_subsuperset_card_eq sub low.le (by omega : d ≤ P.ncard)
  exact (hu l (show M j l ⊂ A from ⟨b,fun z ↦ by have := ncard_le_ncard z; omega⟩)).not_ge
    ((p A e c l).trans ((h.row j).base l))

/-- If all rows are long then every calm stock of size d + 1 lies in
every owner's bundle. It would be safe even without another deletion. -/
lemma some_short {P : Set G} (p : calm u F d P) (size : P.ncard = d + 1)
    (hd : 2 ≤ d) (i : I) : ∃ j, (M j j).ncard ≤ k + d := by
  by_contra! all
  have inside (j) : (M j j).ncard = k + d + 1 ∧ P ⊆ M j j := by
    obtain ⟨n,f,_,rest⟩ := large (h.row j).part.1 (occupied h hu hk j)
      (by omega : Nat.card G ≤ Nat.card I + (k+d)) (all j)
    refine ⟨n,fun x a ↦ ?_⟩
    obtain ⟨l,b⟩ := (h.row j).part.2 x
    by_cases e : l = j
    · subst l; exact b
    have z := rest l e
    rw [z] at b
    rw [← mem_singleton_iff.mp b] at z
    obtain ⟨A,t,s,c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr a)
      (by rw [ncard_singleton]; omega : ({x} : Set G).ncard ≤ d) (by omega : d ≤ P.ncard)
    have v := (h.row j).base l
    rw [z] at v
    exact False.elim ((hu l (show {x} ⊂ A from
      ⟨t,fun w ↦ by have := ncard_le_ncard w; rw [ncard_singleton] at this; omega⟩)).not_ge
      ((p A s c l).trans v))
  apply threat (h.row i).base (h.row i).bad (by rw [(inside i).1]; omega :
    (M i i).ncard = k + P.ncard) (inside i).2 le_rfl
  intro l
  exact (h.row l).pieces ⟨(inside l).2,fun v ↦ by
    have := ncard_le_ncard v; rw [(inside l).1] at this; omega⟩


/-- All calm (d + 1)-sets contain the same d-set, even when d > k. -/
theorem common_kernel (hd : 3 ≤ d) {P : Set G} (p : calm u F d P)
    (size : P.ncard = d + 1) (i : I) :
    ∃ L : Set G, L.ncard = d ∧ ∀ Q, calm u F d Q → Q.ncard = d + 1 → L ⊆ Q := by
  obtain ⟨j,s⟩ := some_short h hu hk m p size (by omega) i
  obtain ⟨l,a,_,b⟩ := trapped h hu m s p size
  obtain ⟨L,t,c⟩ := exists_subset_card_eq b
  refine ⟨L,c,fun Q q n ↦ ?_⟩
  obtain ⟨r,e,f,g⟩ := trapped h hu m s q n
  by_cases eq : l = r
  · subst r; exact t.trans f
  have z : live (M j) = univ := eq_univ_of_forall (occupied h hu hk j)
  have big := fail_large hu (h.row j).bad
  have low : Nat.card I ≤ Nat.card G := by
    choose w v using occupied h hu hk j
    exact Nat.card_le_card_of_injective w fun x y r ↦ (h.row j).part.1 (v x) (r.symm ▸ v y)
  have cnt := triple_size (h.row j).part.1 z (q := Nat.card G - Nat.card I)
    (by omega) a.symm e.symm eq
  omega

theorem dense (hd : 3 ≤ d) (i : I) (P : Set G) (size : d + 2 ≤ P.ncard) :
    ∃ A ⊆ P, FloorDemand u F d A := by
  by_contra none
  have low (Q) (sub : Q ⊆ P) : calm u F d Q := by
    intro A a c l
    exact le_of_not_gt fun g ↦ none ⟨A,a.trans sub,c,l,g⟩
  obtain ⟨Q,b,c⟩ := exists_subset_card_eq (by omega : d + 1 ≤ P.ncard)
  obtain ⟨L,n,all⟩ := common_kernel h hu hk m hd (low Q b) c i
  obtain ⟨x,a⟩ := (ncard_pos (s := L) (by toFinite_tac)).mp (by omega)
  have := ncard_le_ncard_sdiff_add_ncard P {x}
  rw [ncard_singleton] at this
  obtain ⟨U,z,e⟩ := exists_subset_card_eq (by omega : d + 1 ≤ (P \ {x}).ncard)
  exact (z (all U (low U (z.trans sdiff_subset)) e a)).2 rfl

end FairMany.Local
