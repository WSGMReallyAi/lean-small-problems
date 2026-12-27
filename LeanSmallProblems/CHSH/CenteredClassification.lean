module
public import LeanSmallProblems.CHSH.CenteredInverse

/-! # Exact calibrated classification and compression to a prescribed finite experiment -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Bundle
universe u v
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq J]
  {l : J} (d : I → Demand l)

/-- The original arbitrary strategy can live in independently larger universes
in Strategy.compress below. This bundled statement uses the universes
of the input labels and of the canonical output space. -/
def Joint : Prop :=
  ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (A : Option I → Type v) (_ : ∀ x, Fintype (A x))
    (S : Strategy J H (Option I) A), S.Symmetric ∧ S.Calibrates none ∧
      ∀ i, S.Fits none (some i) (d i)

def Framed : Prop :=
  ∃ f : Frames J (Slot d) (Answer J) Bool (Option I) (Answer J),
    f.strategy.Calibrates none ∧ ∀ i, f.strategy.Fits none (some i) (d i)

theorem framed_joint (h : Framed d) : Joint d := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨Room d, inferInstance, inferInstance, inferInstance, fun _ => Answer J,
    fun _ => inferInstance, f.strategy, f.symmetric, hf, hh⟩

theorem slots_count : Fintype.card (Slot d) = #(angles d) * (Fintype.card J - 1) := by
  simp only [Slot, Fintype.card_prod, Fintype.card_coe, card_erase_of_mem (mem_univ _),
    card_univ]

theorem bundle_dimension (B E : Type*) [Fintype B] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Module.finrank ℝ (Bundle B E) =
      Fintype.card B * Module.finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (B → E)).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem room_dimension : Module.finrank ℝ (Room d) =
    #(angles d) * (Fintype.card J - 1) * ((Fintype.card J + 3) * 2) := by
  exact (bundle_dimension (Slot d) (Plane (Answer J) Bool)).trans
    (by rw [bundle_dimension (Answer J) (Space Bool), slots_count, answer_count]
        simp only [Space, finrank_euclideanSpace, Fintype.card_bool])

variable [Nonempty I] [Nontrivial J]

theorem classification : Joint d ↔ totalCost d ≤ 1 := by
  constructor
  · rintro ⟨H,hH,hE,hC,A,hA,S,hs,ho,hi⟩
    exact S.necessary d hs ho some hi
  exact fun h => framed_joint d (inverse h)

theorem frame_iff : Framed d ↔ totalCost d ≤ 1 :=
  ⟨fun h => (classification d).mp (framed_joint d h), fun h => inverse h⟩

/-- No dimension or answer bound in the source. The target uses
two-dimensional partner blocks and at most d+3 visible answers. -/
theorem Strategy.compress {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : X → Type*} [∀ x, Fintype (A x)] (S : Strategy J H X A) {o : X}
    (hs : S.Symmetric) (ho : S.Calibrates o)
    (row : I → X) (hr : ∀ i, S.Fits o (row i) (d i)) :
    Framed d :=
  (frame_iff d).mpr (S.necessary d hs ho row hr)

end CHSH.Centered
