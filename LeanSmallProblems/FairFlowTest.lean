module

public import LeanSmallProblems.FairFlowComponent

/-! Global efficiency from tests on at most s + 1 groups. Groups need
not have the same size and the distinguished sets may vary within groups. -/
@[expose] public section
namespace FairMany.Flow
open Set

variable {A G V I : Type*} [LinearOrder V] [Fintype A] [Finite G]
  {u : A → Set G → V} {K : A → Set G} {X Y : A → Set G} {g : A → I}

noncomputable def cost (X : A → Set G) := ∑ i, (X i).ncard

/-- Any simultaneous weak improvement uses at least the original total.
At equality every agent must be indifferent. -/
def Stable (u : A → Set G → V) (X Y : A → Set G) :=
  cost X ≤ cost Y ∧ (cost X = cost Y → ∀ i, u i (Y i) ≤ u i (X i))

/-- Only agents in the indicated groups can submit new bundles. A good
may appear repeatedly as filler, but only once as distinguished. -/
def Tests (u : A → Set G → V) (K : A → Set G) (g : A → I) (X : A → Set G) (r : ℕ) :=
  ∀ (S : Finset I), S.card ≤ r → ∀ Y : A → Set G,
    (∀ i, g i ∉ S → Y i = X i) → Feasible (fun i ↦ Y i ∩ K i) →
    (∀ i, u i (X i) ≤ u i (Y i)) → Stable u X Y

/-- Even a saving without a strict gain is impossible at an optimum,
since the spare good can be added to one bundle. -/
theorem necessary (p : Partitioned X) (po : Efficient u X)
    (r : CoreMonotone u K) (strict : ∀ i, StrictMono (u i))
    (f : Feasible (fun i ↦ Y i ∩ K i)) (w : ∀ i, u i (X i) ≤ u i (Y i)) :
    Stable u X Y := by
  classical
  rcases lt_or_ge (cost X) (cost Y) with lt|le
  · exact ⟨lt.le,fun eq ↦ False.elim (lt.ne eq)⟩
  have total : cost X = Nat.card G := p.sum_sizes
  obtain ⟨Z,z,b,n⟩ := r.realize Y f (le.trans_eq total)
  have pay (i) := (w i).trans (b i)
  refine ⟨?_,fun _ i ↦ (b i).trans (po Z z pay i)⟩
  by_contra! small
  have gap : (⋃ i, Z i).ncard < (univ : Set G).ncard := by
    rw [← z.sum_sizes,ncard_univ,← total]
    simp_rw [n]
    exact small
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp (fun h ↦ gap.not_ge (ncard_le_ncard h))
  obtain ⟨i,_⟩ := p.2 x
  let W j := if j = i then insert x (Z j) else Z j
  have sub (j) : Z j ⊆ W j := by
    unfold W
    split
    · exact subset_insert _ _
    exact Subset.rfl
  have ok {j y} (a : y ∈ W j) : y ∈ Z j ∨ y = x ∧ j = i := by
    unfold W at a
    split at a
    · exact (mem_insert_iff.mp a).elim (fun e ↦ .inr ⟨e,by assumption⟩) .inl
    exact .inl a
  have feas : Feasible W := by
    intro j l y a c
    rcases ok a with a|⟨rfl,rfl⟩ <;> rcases ok c with c|⟨e,t⟩
    · exact z a c
    · exact False.elim (hx (mem_iUnion.mpr ⟨j,e ▸ a⟩))
    · exact False.elim (hx (mem_iUnion.mpr ⟨l,c⟩))
    · exact t.symm
  have inc : Z i ⊂ W i :=
    ⟨sub i,fun h ↦ hx (mem_iUnion.mpr ⟨i,h (by simp [W])⟩)⟩
  exact (strict i inc).not_ge ((po W feas
    (fun j ↦ (pay j).trans ((strict j).monotone (sub j))) i).trans (pay i))

omit [Finite G] in
lemma join_stable {Z W : A → Set G} (y : Stable u X Y) (z : Stable u X Z)
    (split : ∀ i, (W i = Y i ∧ X i = Z i) ∨ (W i = Z i ∧ X i = Y i)) :
    Stable u X W := by
  have eq : cost W + cost X = cost Y + cost Z := by
    unfold cost
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases split i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]; omega
  have := y.1
  have := z.1
  refine ⟨by omega,fun _ i ↦ ?_⟩
  rcases split i with ⟨a,_⟩|⟨a,_⟩
  · rw [a]; exact y.2 (by omega) i
  rw [a]; exact z.2 (by omega) i

/-- C only has to contain goods distinguished by two different groups. -/
def Shared (K : A → Set G) (g : A → I) (C : Finset G) :=
  ∀ ⦃i j x⦄, x ∈ K i → x ∈ K j → g i ≠ g j → x ∈ C

omit [Finite G] in
lemma local_to_global {C : Finset G} (sh : Shared K g C) (p : Feasible X)
    (test : Tests u K g X (C.card + 1)) (f : Feasible Y)
    (pay : ∀ i, u i (X i) ≤ u i (Y i)) : Stable u X Y := by
  classical
  let L (x : G) (v w : I) := ∃ i j, x ∈ X i ∧ x ∈ Y j ∧ g i = v ∧ g j = w
  have uniq : ∀ ⦃x i j v w⦄, L x i j → L x v w → i = v ∧ j = w := by
    rintro x _ _ _ _ ⟨i,j,a,b,rfl,rfl⟩ ⟨v,w,c,d,rfl,rfl⟩
    exact ⟨congrArg g (p a c),congrArg g (f b d)⟩
  let cut (S : Finset I) (i : A) := if g i ∈ S then Y i else X i
  have small (S : Finset I) (cl : Closed C L S) (sz : S.card ≤ C.card+1) :
      Stable u X (cut S) := by
    apply test S sz _ (fun i h ↦ ite_eq_right h)
    · have sep {i j x} (a : x ∈ X i) (b : x ∈ Y j) (c : x ∈ K i) (d : x ∈ K j)
          (no : g i ∉ S) (yes : g j ∈ S) : False :=
        no ((cl (sh c d (fun e ↦ no (e.symm ▸ yes))) ⟨i,j,a,b,rfl,rfl⟩).mpr yes)
      intro i j x a b
      change x ∈ cut S i ∩ K i at a
      change x ∈ cut S j ∩ K j at b
      unfold cut at a b
      split at a <;> split at b
      · exact f a.1 b.1
      · exact False.elim (sep b.1 a.1 b.2 a.2 (by assumption) (by assumption))
      · exact False.elim (sep a.1 b.1 a.2 b.2 (by assumption) (by assumption))
      exact p a.1 b.1
    intro i
    split
    · exact pay i
    exact le_rfl
  have all (S : Finset I) (cl : Closed C L S) : Stable u X (cut S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases ne : S.Nonempty
      · obtain ⟨T,ts,nt,sz,ct⟩ := component C L uniq cl ne
        have proper : S \ T ⊂ S := by
          obtain ⟨x,hx⟩ := nt
          exact ⟨Finset.sdiff_subset,fun h ↦ (Finset.mem_sdiff.mp (h (ts hx))).2 hx⟩
        have rest : Closed C L (S \ T) := by
          intro x hx i j a
          simp only [Finset.mem_sdiff,cl hx a,ct hx a]
        apply join_stable (small T ct sz) (ih _ proper rest)
        intro i
        by_cases h : g i ∈ T
        · left; simp [cut,h,ts h]
        right; simp [cut,h]
      rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact small _ (by simp [Closed]) (by simp)
  have eq : cut (Finset.univ.image g) = Y := by funext i; simp [cut]
  rw [← eq]
  exact all _ (by
    rintro x hx v w ⟨i,j,_,_,rfl,rfl⟩
    simp)

/-- Despite arbitrary numbers and sizes of groups, one needs to test
at most one more group than there are shared goods. -/
theorem efficient_iff {C : Finset G} (sh : Shared K g C) (p : Partitioned X)
    (r : CoreMonotone u K) (strict : ∀ i, StrictMono (u i)) :
    Efficient u X ↔ Tests u K g X (C.card + 1) := by
  refine ⟨fun po _ _ _ _ f w ↦ necessary p po r strict f w,?_⟩
  intro test Y f w
  have h := local_to_global sh p.1 test f w
  have cap : cost Y ≤ cost X := by
    unfold cost
    rw [p.sum_sizes,f.sum_sizes,← ncard_univ]
    exact ncard_le_ncard (subset_univ _)
  exact h.2 (le_antisymm h.1 cap)

end FairMany.Flow
