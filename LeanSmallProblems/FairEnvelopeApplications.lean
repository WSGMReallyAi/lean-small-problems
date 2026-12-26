module

public import LeanSmallProblems.FairEnvelopeSharp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith

/-! Relation to strictly increasing valuations, submodularity on a
real utility scale and a single global set of hidden goods. -/
@[expose] public section
namespace FairMany.Envelope
open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {X : I → Set G} {k : ℕ}

omit [Finite I] [Finite G] in
theorem strict_iff (m : ∀ i, StrictMono (u i)) :
    cores u ↔ ∀ i j, u i = u j := by
  have bound (h : cores u) (i j : I) (B : Set G) : u i B ≤ u j B := by
    obtain ⟨P,s,e,w⟩ := h j B
    have b : B ⊆ P := by_contradiction fun q ↦ (m j (show P ⊂ B from ⟨s,q⟩)).ne e
    exact w B b i
  constructor
  · exact fun h i j ↦ funext fun A ↦ le_antisymm (bound h i j A) (bound h j i A)
  exact fun h j B ↦ ⟨B,Subset.rfl,rfl,fun _ _ i ↦ (congrFun (h i j) _).le⟩

omit [Finite G] in
/-- Standard lattice submodularity implies persistence of zero gains. -/
lemma flat_real {v : Set G → ℝ}
    (sm : ∀ A B, v (A ∪ B) + v (A ∩ B) ≤ v A + v B) : flat v := by
  intro A B p e h z
  have l := sm (insert e A) B
  rw [show insert e A ∪ B = insert e B by grind,
    show insert e A ∩ B = A by grind] at l
  linarith

/-- The real-valued hypotheses of Mackenzie and Suzuki, Theorem 4.4,
with a common deletion for every observer of the same target. -/
theorem common_real [Nonempty I] {v : I → Set G → ℝ} {g : Set G → ℝ}
    {C : I → Set (Set G)} (h : Common v g C)
    (sm : ∀ i A B, v i (A ∪ B) + v i (A ∩ B) ≤ v i A + v i B) :
    ∃ Y, Partitioned Y ∧ Efficient v Y ∧ UniformEF 1 v Y :=
  strong h.monotone h.cores (fun i ↦ flat_real (sm i))

omit [Finite G] in
/-- One fixed hidden subset of the market. No need to hide any good
of an unenvied agent. The value of the observer's own bundle is intact. -/
theorem hide [Nonempty I] (x : Feasible X) (po : Efficient u X) (f : UniformEF k u X) :
    ∃ H : Set G, H.ncard ≤ (Nat.card I - 1) * k ∧
      (∀ j, (X j ∩ H).ncard ≤ k) ∧ ∀ i j, u i (X j \ H) ≤ u i (X i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a,good⟩ := source x po
  choose D sub cap ok using f
  let V (j : I) := if j = a then (∅ : Set G) else D j
  have s (j) : V j ⊆ X j := by
    unfold V; split
    · exact empty_subset _
    exact sub j
  let H := ⋃ j, V j
  have eq (j) : X j ∩ H = V j := by
    apply Subset.antisymm
    · rintro g ⟨b,h⟩
      obtain ⟨i,q⟩ := mem_iUnion.mp h
      exact (x (s i q) b) ▸ q
    exact fun _ q ↦ ⟨s j q,mem_iUnion.mpr ⟨j,q⟩⟩
  have v (j) : (V j).ncard ≤ k := by
    by_cases e : j = a
    · simp [V,e]
    simpa [V,e] using cap j
  refine ⟨H,?_,fun j ↦ by rw [eq]; exact v j,?_⟩
  · have c := ncard_iUnion_le_of_fintype V
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      show V a = ∅ by simp [V],ncard_empty,zero_add] at c
    have t := Finset.sum_le_sum (s := Finset.univ.erase a) (fun i _ ↦ v i)
    simpa [Finset.sum_const,Nat.card_eq_fintype_card,H] using c.trans t
  intro i j
  rw [show X j \ H = X j \ V j by rw [← eq]; grind]
  by_cases e : j = a
  · simpa [e,V] using good i
  simpa [V,e] using ok j i

theorem hidden_real [Nonempty I] {v : I → Set G → ℝ} {g : Set G → ℝ}
    {C : I → Set (Set G)} (h : Common v g C)
    (sm : ∀ i A B, v i (A ∪ B) + v i (A ∩ B) ≤ v i A + v i B) :
    ∃ Y, Partitioned Y ∧ Efficient v Y ∧ ∃ H : Set G, H.ncard ≤ Nat.card I - 1 ∧
      (∀ j, (Y j ∩ H).ncard ≤ 1) ∧ ∀ i j, v i (Y j \ H) ≤ v i (Y i) := by
  obtain ⟨Y,y,p,f⟩ := common_real h sm
  exact ⟨Y,y,p,by simpa using hide y.1 p f⟩

end FairMany.Envelope
