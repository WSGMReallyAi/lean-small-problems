module

public import LeanSmallProblems.FairEnvelopePrice

/-! Common witnesses for deletion. The certificate method is adapted
from Mackenzie and Suzuki, arXiv:2607.17811v1, Theorem 4.4.
Choosing the least well-off person among all who envy a target makes
a single allowed deletion work for everyone. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {X : I → Set G} {F : I → Set G → Prop}

/-- Keep the owner's value and ensure owner dominance on all subbundles. -/
def cores (u : I → Set G → R) :=
  ∀ j B, ∃ P ⊆ B, u j P = u j B ∧ ∀ A ⊆ P, ∀ i, u i A ≤ u j A

/-- Only disjoint bundles and an envied target matter. -/
def gains (F : I → Set G → Prop) (u : I → Set G → R) :=
  ∀ i j, i ≠ j → ∀ A B, Disjoint A B → u i A < u i B →
    ∃ D ⊆ B, F j D ∧ u i A < u i (A ∪ D)

omit [Finite G] in
lemma minimum (j : I) (x : Feasible X) (m : ∀ i, Monotone (u i)) (st : stable u X)
    (dom : ∀ A ⊆ X j, ∀ i, u i A ≤ u j A)
    (empty : F j ∅) (step : gains F u) :
    ∃ D ⊆ X j, F j D ∧ ∀ i, u i (X j \ D) ≤ u i (X i) := by
  let S := {i | u i (X i) < u i (X j)}
  by_cases nz : S.Nonempty
  · obtain ⟨i,h,opt⟩ := Set.Finite.exists_minimalFor (fun a ↦ u a (X a)) S (toFinite _) nz
    change u i (X i) < u i (X j) at h
    have ne : i ≠ j := by rintro rfl; exact h.false
    obtain ⟨D,s,p,g⟩ := step i j ne _ _ (disjoint_left.mpr fun _ a b ↦ ne (x a b)) h
    refine ⟨D,s,p,fun a ↦ ?_⟩
    by_cases e : a ∈ S
    · have le : u i (X i) ≤ u a (X a) := le_of_not_gt fun z ↦ z.not_ge (opt e z.le)
      exact (dom _ sdiff_subset a).trans ((st _ _ ne _ s g).trans le)
    exact ((m a) sdiff_subset).trans (le_of_not_gt e)
  refine ⟨∅,empty_subset _,empty,fun i ↦ ?_⟩
  rw [sdiff_empty]
  exact le_of_not_gt fun h ↦ nz ⟨i,h⟩

theorem core_start (m : ∀ i, Monotone (u i)) (core : cores u) :
    ∃ P, Feasible P ∧ Efficient u P ∧ stable u P ∧
      ∀ j, ∀ A ⊆ P j, ∀ i, u i A ≤ u j A := by
  obtain ⟨X,x,po,st⟩ := start (u := u)
  choose P sub eq dom using fun j ↦ core j (X j)
  have p : Feasible P := fun i j _ a b ↦ x (sub i a) (sub j b)
  have e : Efficient u P := by
    intro W w f i
    rw [eq]
    exact po W w (fun a ↦ (eq a).symm.le.trans (f a)) i
  have r : stable u P := by
    intro i j ne D s g
    rw [eq i] at g ⊢
    exact (m j (sdiff_subset_sdiff_left (sub j))).trans (st _ _ ne _ (s.trans (sub j))
      (g.trans_le (m i (union_subset_union_left _ (sub i)))))
  exact ⟨P,p,e,r,dom⟩

theorem general [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    (empty : ∀ j, F j ∅) (single : ∀ j g, F j {g}) (step : gains F u) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ shared F u Y := by
  obtain ⟨P,p,e,r,dom⟩ := core_start m core
  obtain ⟨Y,y,b,h,_⟩ := complete m single p e (fun j ↦ minimum j p m r (dom j) (empty j) step)
  exact ⟨Y,y,b,h⟩

/-- Each target may have its own budget. -/
theorem budgets [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    (k : I → ℕ) (pos : ∀ j, 0 < k j)
    (step : gains (fun j D ↦ D.ncard ≤ k j) u) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧
      ∀ j, ∃ D ⊆ Y j, D.ncard ≤ k j ∧ ∀ i, u i (Y j \ D) ≤ u i (Y i) :=
  general m core (fun _ ↦ by simp) (fun j g ↦ by rw [ncard_singleton]; exact pos j) step

theorem uniform [Nonempty I] (m : ∀ i, Monotone (u i)) (core : cores u)
    {k : ℕ} (pos : 0 < k) (step : gains (fun _ D ↦ D.ncard ≤ k) u) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  budgets m core (fun _ ↦ k) (fun _ ↦ pos) step

end FairMany.Envelope
