module

public import LeanSmallProblems.FairMany

/-! Lifting a fair allocation through a group that can trade distinguished goods. -/

@[expose] public section

namespace FairMany
open Set Function

variable {I G R : Type*} [Finite I] [Finite G] [LinearOrder R]
  {u : I → Set G → R} {Z : I → Set G} {S : Set I} {P : Set G} {k q : ℕ}

/-- Optimality for the agents outside S with only the goods in P available. -/
def CoreOptimal (u : I → Set G → R) (S : Set I) (P : Set G) (Z : I → Set G) : Prop :=
  ∀ Y, Feasible Y → (∀ i ∉ S, Y i ⊆ P) →
    (∀ i ∉ S, u i (Z i) ≤ u i (Y i)) → ∀ i ∉ S, u i (Y i) ≤ u i (Z i)

omit [Finite I] [Finite G] in
private lemma exhaust (hu : ∀ i, StrictMono (u i)) (hn : Sᶜ.Nonempty)
    (opt : CoreOptimal u S P Z) {Y : I → Set G} (hy : Feasible Y)
    (hs : ∀ i ∉ S, Y i ⊆ P) (hv : ∀ i ∉ S, u i (Z i) ≤ u i (Y i)) :
    ∀ x ∈ P, ∃ i ∉ S, x ∈ Y i := by
  classical
  intro x hx
  by_contra! he
  obtain ⟨i,hi⟩ := hn
  change i ∉ S at hi
  let T (j : I) := if j ∈ S then (∅ : Set G) else if j = i then insert x (Y j) else Y j
  have hT : Feasible T := by
    intro j l y hj hl
    unfold T at hj hl
    split_ifs at hj hl <;> grind [Feasible]
  have sub (j) (hj : j ∉ S) : T j ⊆ P := by
    simp only [T,ite_eq_right hj]
    split
    · exact insert_subset hx (hs j hj)
    · exact hs j hj
  have val (j) (hj : j ∉ S) : u j (Z j) ≤ u j (T j) := by
    apply (hv j hj).trans
    apply (hu j).monotone
    simp [T,hj]; split <;> simp
  have lt := hu i (ssubset_insert (he i hi))
  exact lt.not_ge (by simpa [T,hi] using (opt T hT sub val i hi).trans (hv i hi))

/-- When there are q extra goods, a group of |Pᶜ| agents can be removed
if each prefers its assigned good to every residual bundle of size ≤ q+1.
The distinguished goods may change hands within the group. -/
theorem lift_group (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hm : Nat.card G ≤ Nat.card I + q) (hn : Sᶜ.Nonempty)
    (hc : S.ncard = Pᶜ.ncard) (hz : Feasible Z) (hne : ∀ i, (Z i).Nonempty)
    (high : ∀ i ∈ S, ∀ T, T ⊆ P → T.ncard ≤ q + 1 → u i T < u i (Z i))
    (sub : ∀ i ∉ S, Z i ⊆ P) (opt : CoreOptimal u S P Z)
    (fair : ∀ j ∉ S, ∃ D ⊆ Z j, D.ncard ≤ k ∧
      ∀ i ∉ S, u i (Z j \ D) ≤ u i (Z i)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧
      (∀ i, (X i).Nonempty) ∧ UniformEF k u X := by
  classical
  have : Nonempty I := ⟨hn.choose⟩
  obtain ⟨Y,hy,_,hp,hv⟩ := extend hu hz
  have ny (i) : (Y i).Nonempty := by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    have hlt := hu i (empty_ssubset.mpr (hne i))
    exact hlt.not_ge (by simpa [e] using hv i)
  have size (X : I → Set G) (hx : Feasible X) (ne : ∀ i, (X i).Nonempty)
      (i) : (X i).ncard ≤ q + 1 := by
    by_cases h : q < (X i).ncard
    · exact (large hx ne hm h).1.le
    omega
  have pick (i : S) : ∃ x ∈ Y i.val, x ∈ Pᶜ := by
    by_contra! e
    exact (high _ i.property _ (fun _ h ↦ by simpa using e _ h)
      (size Y hy ny _)).not_ge (hv _)
  choose f hf hf' using pick
  have inj : Injective f := fun i j e ↦ Subtype.ext (hy (hf i) (e.symm ▸ hf j))
  have eq : range f = Pᶜ := eq_of_subset_of_ncard_le (range_subset_iff.mpr hf')
    (by rw [ncard_range_of_injective inj,Nat.card_coe_set_eq,hc])
  have sy (i) (hi : i ∉ S) : Y i ⊆ P := by
    intro x hx
    by_contra h
    obtain ⟨j,rfl⟩ : x ∈ range f := eq.symm ▸ (show x ∈ Pᶜ from h)
    exact hi ((hy (hf j) hx) ▸ j.property)
  have full := exhaust hu hn opt hy sy (fun i _ ↦ hv i)
  have single (i : S) : Y i.val = {f i} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr (hf i))
    by_cases h : x ∈ P
    · obtain ⟨j,hj,he⟩ := full x h
      exact False.elim (hj ((hy hx he) ▸ i.property))
    obtain ⟨j,rfl⟩ : x ∈ range f := eq.symm ▸ (show x ∈ Pᶜ from h)
    exact congrArg f (show j = i from Subtype.ext (hy (hf j) hx))
  let X (i : I) := if i ∈ S then Y i else Z i
  have xs (i) (h : i ∈ S) : X i = {f ⟨i,h⟩} := by
    simpa only [X,ite_eq_left h] using single ⟨i,h⟩
  have xc (i) (h : i ∉ S) : X i = Z i := ite_eq_right h
  have part (i) (x) (hx : x ∈ X i) : i ∈ S ↔ x ∉ P := by
    constructor
    · intro hi
      rw [xs i hi,mem_singleton_iff] at hx
      exact hx.symm ▸ hf' _
    · exact fun h ↦ by_contradiction fun hi ↦ h (sub i hi (xc i hi ▸ hx))
  have fx : Feasible X := by
    intro i j x hi hj
    have he := (part i x hi).trans (part j x hj).symm
    by_cases h : i ∈ S
    · exact hy (by simpa [X,h] using hi : x ∈ Y i) (by simpa [X,he.mp h] using hj : x ∈ Y j)
    · exact hz (by simpa [X,h] using hi : x ∈ Z i) (by simpa [X,mt he.mpr h] using hj : x ∈ Z j)
  have same (i) : u i (X i) = u i (Y i) := by
    by_cases h : i ∈ S
    · simp [X,h]
    rw [xc i h]
    exact le_antisymm (hv i) (opt Y hy sy (fun j _ ↦ hv j) i h)
  refine ⟨X,fx,?_,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ P
    · obtain ⟨i,hi,he⟩ := exhaust hu hn opt hz sub (fun _ _ ↦ le_rfl) x h
      exact ⟨i,by rwa [xc i hi]⟩
    obtain ⟨i,rfl⟩ : x ∈ range f := eq.symm ▸ (show x ∈ Pᶜ from h)
    exact ⟨i.val,by rw [xs _ i.property]; simp⟩
  · intro T ht he i
    rw [same]
    exact hp T ht (fun j ↦ by rw [← same]; exact he j) i
  · intro i
    unfold X
    split
    · exact ny i
    · exact hne i
  · intro j
    by_cases h : j ∈ S
    · rw [xs j h]
      refine ⟨_,Subset.rfl,by simpa,fun i ↦ ?_⟩
      rw [sdiff_self]
      exact (hu i).monotone (empty_subset _)
    rw [xc j h]
    obtain ⟨D,hd,hk',hs⟩ := fair j h
    refine ⟨D,hd,hk',fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · rw [same]
      exact ((hu i).monotone sdiff_subset).trans
        ((high i hi _ (sub j h) (size Z hz hne j)).le.trans (hv i))
    rw [xc i hi]
    exact hs i hi

end FairMany
