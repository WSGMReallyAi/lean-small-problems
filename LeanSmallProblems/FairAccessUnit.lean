module

public import LeanSmallProblems.FairAccessPiece

/-! A uniform two-group test under unit group capacities. -/
@[expose] public section
namespace FairMany.Access
open Set

variable {A G V I : Type*} [LinearOrder V] [Fintype A] [Finite G]
  {u : A → Set G → V} {P E X Y : A → Set G} {q : A → ℕ} {g : A → I}

omit [Finite G] in
lemma simple_of_load (bound : ∀ j, Pool.load g q j ≤ 1) (X Y E : A → Set G) :
    Simple g (need E q X) (need E q Y) := by
  classical
  let R j := Finset.univ.filter fun i ↦ g i = j
  have m (i) : i ∈ R (g i) := by simp [R]
  have cap (i) : q i ≤ 1 := (Finset.single_le_sum
    (f := q) (fun _ _ ↦ Nat.zero_le _) (m i)).trans (bound _)
  constructor
  · intro i
    have := cap i
    unfold need; omega
  intro i j e h t
  by_contra n
  have sub : {i,j} ⊆ R (g i) :=
    Finset.insert_subset (m i) (Finset.singleton_subset_iff.mpr (e.symm ▸ m j))
  have s := (Finset.sum_le_sum_of_subset sub (f := q)).trans (bound _)
  rw [Finset.sum_insert (by simpa using n),Finset.sum_singleton] at s
  unfold need at h t
  omega

theorem unit_local (pr : Pool.Private P g) (p : Feasible X)
    (bound : ∀ j, Pool.load g q j ≤ 1) (test : Tests u P E q g X 2)
    (y : Feasible Y) (pay : ∀ i, u i (X i) ≤ u i (Y i)) : Flow.Stable u X Y := by
  classical
  let Z := Pool.cut g X Y
  let d S := need E q (Z S)
  have onS (i) (S) : Z S i = if g i ∈ S then Y i else X i := rfl
  have all (S : Finset I) (c : Hall E (d S)) : Flow.Stable u X (Z S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases sm : S.card ≤ 2
      · apply test S sm _ (fun i h ↦ by simp [onS,h]) _ c
        · intro i
          by_cases e : g i ∈ S <;> simp [onS,e,pay]
        intro i j v l r
        have e := pr l.2 r.2
        have a := l.1
        have b := r.1
        rw [onS,e] at a
        rw [onS] at b
        by_cases h : g j ∈ S
        · rw [ite_eq_left h] at a b
          exact y a b
        rw [ite_eq_right h] at a b
        exact p a b
      have ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T,ts,nt,sz,l,r⟩ := piece (of_feasible (E := E) (q := q) p) c
        (simple_of_load bound _ _ _) ne (fun i h ↦ by simp [d,need,onS,h])
      have lt : T ⊂ S := ⟨ts,fun h ↦ by have := Finset.card_le_card h; omega⟩
      have rt : S \ T ⊂ S := by
        obtain ⟨i,hx⟩ := nt
        exact ⟨Finset.sdiff_subset,fun h ↦ (Finset.mem_sdiff.mp (h (ts hx))).2 hx⟩
      have a : Hall E (d T) := by
        apply l.mono
        intro i
        by_cases h : g i ∈ T
        · simp [d,need,onS,h,ts h]
        simp [d,need,onS,h]
      have b : Hall E (d (S \ T)) := by
        apply r.mono
        intro i
        by_cases h : g i ∈ T <;> simp [d,need,onS,h]
      apply Flow.join_stable (ih T lt a) (ih _ rt b)
      intro i
      by_cases h : g i ∈ T
      · left; simp [onS,h,ts h]
      right; simp [onS,h]
  have eq : Z (Finset.univ.image g) = Y := by funext i; simp [onS]
  rw [← eq]
  exact all _ (by unfold d; rw [eq]; exact of_feasible y)

theorem unit_iff (pr : Pool.Private P g) (p : Partitioned X)
    (r : Respects u P E q) (sep : ∀ i j, Disjoint (P i) (E j))
    (strict : ∀ i, StrictMono (u i)) (bound : ∀ j, Pool.load g q j ≤ 1) :
    Efficient u X ↔ Tests u P E q g X 2 := by
  refine ⟨fun po ↦ necessary r sep strict p po _,fun test Y y w ↦ ?_⟩
  have h := unit_local pr p.1 bound test y w
  have cap : Flow.cost Y ≤ Flow.cost X := by
    unfold Flow.cost
    rw [p.sum_sizes,y.sum_sizes,← ncard_univ]
    exact ncard_le_ncard (subset_univ _)
  exact h.2 (le_antisymm h.1 cap)

end FairMany.Access
