module

public import LeanSmallProblems.FairEnvelope

/-! Application to the common envelope in Mackenzie and Suzuki,
arXiv:2607.17811v1, Theorem 4.4. The output is strong EF1 (sEF1),
in the sense of Hosseini et al., arXiv:1907.02583, Definition 1. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {g : Set G → R} {C : I → Set (Set G)}

/-- Written with an attained maximum so no arithmetic on the utility
scale is necessary. -/
structure Common (u : I → Set G → R) (g : Set G → R) (C : I → Set (Set G)) : Prop where
  mono : Monotone g
  down : ∀ i, ∀ B ∈ C i, ∀ A ⊆ B, A ∈ C i
  attains : ∀ i B, ∃ A ⊆ B, A ∈ C i ∧ u i B = g A
  bound : ∀ i B, ∀ A ⊆ B, A ∈ C i → g A ≤ u i B

omit [Finite I] [Finite G] in
theorem Common.monotone (h : Common u g C) (i : I) : Monotone (u i) := by
  intro A B f
  obtain ⟨P,a,p,w⟩ := h.attains i A
  exact w.le.trans (h.bound i B _ (a.trans f) p)

omit [Finite I] [Finite G] in
theorem Common.cores (h : Common u g C) : Envelope.cores u := by
  intro j B
  obtain ⟨P,a,p,w⟩ := h.attains j B
  refine ⟨P,a,le_antisymm (h.monotone j a)
    (w.le.trans (h.bound j P P Subset.rfl p)),?_⟩
  intro A s i
  obtain ⟨D,d,_,e⟩ := h.attains i A
  exact e.le.trans ((h.mono d).trans (h.bound j A A Subset.rfl (h.down j _ p A s)))

omit [Finite G] in
/-- A single ordered value scale is enough to recover the common
envelope representation, with endogenous certificate families. -/
theorem recover [Nonempty I] (m : ∀ i, Monotone (u i)) (h : cores u) :
    ∃ g C, Common u g C := by
  classical
  choose f _ opt using fun A ↦ Set.Finite.exists_maximalFor (fun i ↦ u i A)
    univ (toFinite _) univ_nonempty
  let v A := u (f A) A
  have top (i A) : u i A ≤ v A :=
    le_of_not_gt fun r ↦ r.not_ge (opt A (j := i) trivial r.le)
  let T i := {B | ∀ A ⊆ B, ∀ j, u j A ≤ u i A}
  refine ⟨v,T,fun A B p ↦ (m (f A) p).trans (top _ B),?_,?_,?_⟩
  · exact fun _ _ w _ sub A p ↦ w A (p.trans sub)
  · intro i B
    obtain ⟨P,s,e,d⟩ := h i B
    exact ⟨P,s,d,e.symm.trans (le_antisymm (top _ _) (d _ Subset.rfl _))⟩
  exact fun i _ A s d ↦ (d A Subset.rfl (f A)).trans (m i s)

/-- Zero marginal gains persist on larger bundles. -/
def flat (v : Set G → R) :=
  ∀ A B : Set G, A ⊆ B → ∀ e ∉ B, v (insert e A) ≤ v A → v (insert e B) ≤ v B

lemma jump {v : Set G → R} (m : Monotone v) (h : flat v)
    (A B : Set G) (better : v A < v B) : ∃ e ∈ B, v A < v (insert e A) := by
  by_contra! no
  have aux (S : Set G) (sub : S ⊆ B) : v (A ∪ S) ≤ v A := by
    induction S, toFinite S using Set.Finite.induction_on with
    | empty => simp
    | @insert e S he _ ih =>
      rw [union_insert]
      have b := ih (fun _ p ↦ sub (mem_insert_of_mem _ p))
      by_cases w : e ∈ A ∪ S
      · rwa [insert_eq_of_mem w]
      exact (h A _ subset_union_left e w (no e (sub (mem_insert _ _)))).trans b
  exact better.not_ge ((m subset_union_right).trans (aux B Subset.rfl))

theorem strong [Nonempty I] (m : ∀ i, Monotone (u i)) (h : cores u)
    (z : ∀ i, flat (u i)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 1 u Y := by
  apply uniform m h (by omega)
  intro i _ _ A B _ b
  obtain ⟨e,p,q⟩ := jump (m i) (z i) A B b
  exact ⟨{e},singleton_subset_iff.mpr p,by simp,by simpa using q⟩

omit [Finite G] in
theorem dr_flat {v : Set G → ℕ} (h : FairDivision.DR v) : flat v := by
  intro A B s e o p
  have := h A B s e o
  omega

theorem common_dr [Nonempty I] {u : I → Set G → ℕ} {g : Set G → ℕ}
    (h : Common u g C) (dr : ∀ i, FairDivision.DR (u i)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 1 u Y :=
  strong h.monotone h.cores (fun i ↦ dr_flat (dr i))

end FairMany.Envelope
