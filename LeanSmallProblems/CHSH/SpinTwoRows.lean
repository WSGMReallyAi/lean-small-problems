module

public import LeanSmallProblems.CHSH.SpinStability

/-! # Two rows per direction suffice for the optimal error -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Finset

variable {E J L I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Select a largest entry, then a largest entry outside its owner.
For each choice of the active receiver, every dropped constraint is
dominated by a retained constraint at the same setting. -/
lemma select_pair [Finite L] (f : L → J) (o : L → I) (t : L → ℝ) (x : J) :
    ∃ S : Finset L, S.card ≤ 2 ∧ (∀ j ∈ S, f j = x) ∧
      ∀ j, f j = x → ∀ k : OnePoint I, ∃ b ∈ S, |t j| ≤ |t b| ∧
        Cap.flag k (o b) ≤ Cap.flag k (o j) := by
  classical
  let _ := Fintype.ofFinite L
  let A := univ.filter (fun j => f j = x)
  have mem (j) : j ∈ A ↔ f j = x := by simp [A]
  by_cases ne : A.Nonempty
  · obtain ⟨b, hb, top⟩ := A.exists_max_image (fun j => |t j|) ne
    let B := A.filter (fun j => o j ≠ o b)
    by_cases ne' : B.Nonempty
    · obtain ⟨c, hc, other⟩ := B.exists_max_image (fun j => |t j|) ne'
      obtain ⟨hca, hcb⟩ := mem_filter.mp hc
      refine ⟨{b, c}, (card_insert_le _ _).trans (by simp), ?_, ?_⟩
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact (mem _).mp hb
        exact (mem _).mp hca
      intro j hj k
      by_cases e : k = ↑(o b)
      · by_cases g : o j = o b
        · exact ⟨b, by simp, top j ((mem _).mpr hj), by rw [g]⟩
        have h : k ≠ ↑(o c) := fun eq => hcb (OnePoint.coe_injective (eq.symm.trans e))
        exact ⟨c, by simp, other j (mem_filter.mpr ⟨(mem _).mpr hj, g⟩),
          by rw [Cap.flag_ne h]; exact Cap.flag_pos _ _⟩
      exact ⟨b, by simp, top j ((mem _).mpr hj),
        by rw [Cap.flag_ne e]; exact Cap.flag_pos _ _⟩
    refine ⟨{b}, by simp, by simpa using (mem _).mp hb, fun j hj _ => ?_⟩
    have g : o j = o b := by
      by_contra e
      exact ne' ⟨j, mem_filter.mpr ⟨(mem _).mpr hj, e⟩⟩
    exact ⟨b, by simp, top j ((mem _).mpr hj), by rw [g]⟩
  exact ⟨∅, by simp, by simp, fun j hj => (ne ⟨j, (mem j).mpr hj⟩).elim⟩

/-- A single subtable works simultaneously for all tolerances. There is
no need for feasibility of the input table. -/
theorem two_rows [Fintype L] [DecidableEq J] {n : J → E} (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (f : L → J) (o : L → I) (t : L → ℝ) :
    ∃ F : Finset L, F.card ≤ (univ.image f).card * 2 ∧
      (∀ x, (F.filter (fun j => f j = x)).card ≤ 2) ∧
      ∀ δ : ℝ, 0 ≤ δ → (Near δ o (n ∘ f) t ↔
        Near δ (fun j : F => o j) (fun j => n (f j)) (fun j => t j)) := by
  classical
  choose S card atx pick using select_pair f o t
  let F := (univ.image f).biUnion S
  have hf (j) : j ∈ F → j ∈ S (f j) := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    rw [atx x j hx]
    exact hx
  refine ⟨F, card_biUnion_le_card_mul _ _ _ (fun x _ => card x), fun x => ?_, ?_⟩
  · refine (card_le_card ?_).trans (card x)
    intro j hj
    obtain ⟨h, e⟩ := mem_filter.mp hj
    rw [← e]
    exact hf j h
  intro δ hd
  refine ⟨fun h => h.restrict Subtype.val, fun h => ?_⟩
  obtain ⟨k, r, hr, fit⟩ := (uniform_iff (fun j : F => unit (f j)) hd).mp h
  refine realize_center (fun j => unit (f j)) hd ⟨k, r, hr, fun j => ?_⟩
  obtain ⟨b, hb, ht, flag⟩ := pick (f j) j rfl k
  have bf : b ∈ F := mem_biUnion.mpr ⟨f j, mem_image_of_mem f (mem_univ j), hb⟩
  have g := fit ⟨b, bf⟩
  have e : f b = f j := atx (f j) _ hb
  simp only [Function.comp_apply, e] at g ⊢
  have nn : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
  exact (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub ht le_rfl) le_rfl) 2).trans
    (g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right flag nn)))

end CHSH.Quantum.Error
