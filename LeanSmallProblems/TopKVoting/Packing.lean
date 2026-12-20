module

public import LeanSmallProblems.TopKVoting.Slots

/-! # Committees from disjoint top sets in decreasing order of group weight -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Packing
open World Committee

variable {V : Type} {n N q s : ℕ}

/-- The selected sets are disjoint, and every set intersects a selected
set of at least the same weight. -/
theorem greedy (T : V → Finset (Fin n)) (m : V → ℝ) (hn : ∀ i, (T i).Nonempty)
    (F : Finset V) :
    ∃ G ⊆ F, (G : Set V).PairwiseDisjoint T ∧
      ∀ i ∈ F, ∃ j ∈ G, m i ≤ m j ∧ ∃ e ∈ T j, e ∈ T i := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · subst F
      exact ⟨∅,by simp⟩
    obtain ⟨a,ha,hm⟩ := F.exists_max_image m h
    let D := F.filter fun i => Disjoint (T a) (T i)
    have hs : D ⊂ F := by
      refine ⟨filter_subset _ _,fun he => ?_⟩
      obtain ⟨e,he'⟩ := hn a
      exact disjoint_left.mp (mem_filter.mp (he ha)).2 he' he'
    obtain ⟨G,hg,hp,hw⟩ := ih D hs
    refine ⟨insert a G,insert_subset ha (hg.trans hs.1),?_,?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hj with rfl|hj₁
      · exact False.elim (hij rfl)
      · exact (mem_filter.mp (hg hj₁)).2
      · exact (mem_filter.mp (hg hi₁)).2.symm
      · exact hp hi₁ hj₁ hij
    · intro i hi
      by_cases he : Disjoint (T a) (T i)
      · obtain ⟨j,hj,hij,h'⟩ := hw i (mem_filter.mpr ⟨hi,he⟩)
        exact ⟨j,mem_insert_of_mem hj,hij,h'⟩
      · exact ⟨a,mem_insert_self _ _,hm i hi,not_disjoint_iff.mp he⟩

theorem cover [Finite V] (T : V → Finset (Fin n)) (m : V → ℝ)
    (hq : 0 < q) (ht : ∀ i, (T i).card = q) (hs : s ≤ n)
    (hcap : n < (s / q + 1) * q) :
    ∃ C : Finset (Fin n), C.card = s ∧
      ∀ i, ∃ j, T j ⊆ C ∧ m i ≤ m j ∧ ∃ e ∈ T j, e ∈ T i := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨G,_,hp,hw⟩ := greedy T m (fun i => card_pos.mp (by rw [ht]; exact hq)) univ
  have hh : (G.biUnion T).card = G.card * q := by
    rw [card_biUnion hp]
    simp [ht]
  have hl : G.card * q ≤ n := by
    rw [← hh]
    simpa using (card_le_univ (G.biUnion T))
  have hb : G.card ≤ s / q := by
    by_contra! h
    exact (not_le_of_gt hcap) ((Nat.mul_le_mul_right q h).trans hl)
  have hu : (G.biUnion T).card ≤ s := by
    rw [hh]
    exact (Nat.le_div_iff_mul_le hq).mp hb
  obtain ⟨C,hc,_,hcs⟩ := exists_subsuperset_card_eq (subset_univ (G.biUnion T)) hu
    (by simpa using hs)
  refine ⟨C,hcs,fun i => ?_⟩
  obtain ⟨j,hj,hm,he⟩ := hw i (mem_univ _)
  exact ⟨j,(subset_biUnion_of_mem T hj).trans hc,hm,he⟩

/-- One row per reported type, including any zero-weight types. The
committee is chosen before the distance table and the comparator. -/
theorem guarantee [Fintype V] (T : V → Finset (Fin n)) (m : V → ℝ)
    (U : Fin N → Finset (Fin n)) (hu : ∀ C : Finset (Fin n), C.card = s → ∃ a, U a = C)
    (hm : ∀ i, 0 ≤ m i) (hq : 0 < q) (ht : ∀ i, (T i).card = q) (hs : s ≤ n)
    (hcap : n < (s / q + 1) * q) :
    ∃ a, ∀ (x : Table V n) (y : Table V N), Valid x → OrderCost x U q y →
      (∀ i o e, e ∈ T i → x i e ≤ y i o) → ∀ o,
      ∑ i, m i * y i a ≤ (1+2*(Fintype.card V:ℝ)) * ∑ i, m i * y i o := by
  obtain ⟨C,hc,h⟩ := cover T m hq ht hs hcap
  obtain ⟨a,ha⟩ := hu C hc
  refine ⟨a,fun x y hx hy he o => ?_⟩
  have hv (i : V) : 0 ≤ y i o := by
    obtain ⟨e,hi⟩ := card_pos.mp (show 0 < (T i).card by rw [ht]; exact hq)
    exact (hx.1 i e).trans (he i o e hi)
  apply Slots.charge m (fun i => y i a) (fun i => y i o) hm hv
  intro i
  obtain ⟨j,hj,hmj,e,hej,hei⟩ := h i
  exact ⟨j,hmj,Slots.overlap hx hy (ha.symm ▸ hj) (ht j) (he j o) ⟨e,hej,he i o e hei⟩⟩

end TopKVoting.Packing
