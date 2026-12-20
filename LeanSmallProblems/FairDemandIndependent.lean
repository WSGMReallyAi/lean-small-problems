module

public import LeanSmallProblems.FairDemandBits

/-! One bit for every nonempty coalition avoiding the target, independently. -/
@[expose] public section
namespace FairMany.Deletion.Bits
open Set Sum
variable {I : Type}

open Classical in
noncomputable def key (j : I) (B : Set (Set I)) : Masks I (Goods I) :=
  fun i S ↦ if i = j then code j B (S \ {j}) else ∅

noncomputable def table (j : I) (B : Set (Set I)) : Table I :=
  single j fun S ↦ price B (S \ {j})

variable [Finite I]

lemma cost (j : I) (B : Set (Set I)) (D : Set (Goods I)) :
    table j B j (covered (key j B) j D) ≤ D.ncard := by
  classical
  let U := covered (key j B) j D \ {j}
  suffices h : price B U ≤ D.ncard by simpa [table,single,U] using h
  have extract (i) (a : i ∈ U) :
      ∃ S, i ∈ S ∧ S ⊆ U ∧ code j B S ⊆ D := by
    obtain ⟨⟨T,b,c⟩,e⟩ := a
    exact ⟨T \ {j},⟨b,e⟩,fun _ w ↦ ⟨⟨T,w.1,c⟩,w.2⟩,by simpa [key] using c⟩
  rcases U.eq_empty_or_nonempty with e|⟨i,a⟩
  · simp [e,price]
  obtain ⟨S,b,s,c⟩ := extract i a
  have sub : base U S ⊆ D := by
    rintro g (⟨x,w,rfl⟩|w)
    · obtain ⟨T,t,_,q⟩ := extract x w
      exact q (lower t j B (.inl ⟨x,t,rfl⟩))
    exact c (lower b j B (.inr w))
  rcases sub.eq_or_ssubset with e|lt
  · have back : U ⊆ S := by
      intro x w
      obtain ⟨T,t,_,q⟩ := extract x w
      have h : T = S := unique_tag (A := U) (fun _ h ↦ e.ge (q (lower t j B (.inr h))))
      exact h ▸ t
    rw [Subset.antisymm back s,← code_size j]
    exact ncard_le_ncard c
  have n := ncard_lt_ncard lt
  rw [base_size] at n
  unfold price
  split_ifs <;> omega

lemma fits (j : I) (B : Set (Set I)) : Fits (table j B) (allot j) (key j B) := by
  classical
  constructor
  · intro i S
    by_cases e : i = j
    · subst i
      simp only [key,↓reduceIte]
      have sub : base (S \ {j}) (S \ {j}) ⊆ allot j j := by
        rintro _ (⟨_,_,rfl⟩|⟨_,rfl⟩) <;> rfl
      unfold code
      split_ifs
      · exact empty_subset _
      · exact insert_subset (show inl j ∈ allot j j from rfl) sub
      exact sub
    simp [key,e]
  · intro i S
    by_cases e : i = j <;> simp [table,key,single,e,code_size]
  · intro i D _
    by_cases e : i = j
    · subst i; exact cost j B D
    simp [table,single,e]
  intro i e
  have a : inl i ∈ allot j i := rfl
  rw [e] at a
  exact False.elim a

theorem independent (j : I) :
    Nat.card (Goods I) = 4 * Nat.card I ∧ Partitioned (allot j) ∧
    ∀ B : Set (Set I), Realizes (table j B) (allot j) :=
  ⟨count I,full j,fun B ↦ (fits j B).realize (row j B).single_valid (full j)⟩

omit [Finite I] in
theorem read_bit (j : I) (B : Set (Set I)) (S : Set I) (a : S.Nonempty) (e : j ∉ S) :
    Nat.card I + S.ncard < table j B j S ↔ S ∈ B := by
  classical
  have s : S \ {j} = S := by
    ext i; simp only [mem_sdiff,mem_singleton_iff]; grind
  simp only [table,single,↓reduceIte,s,price,a.ne_empty]
  split_ifs <;> simp_all [Nat.add_comm]

end FairMany.Deletion.Bits
