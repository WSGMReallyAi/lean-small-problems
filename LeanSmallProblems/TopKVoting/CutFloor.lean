module

public import LeanSmallProblems.TopKVoting.CutSparse

/-! # Eliminating the common column vector after projecting all the plans -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CutFloor
open SparseBlock SparseProjection SparseOffers SparseCoalitions SparseFine SparseCone

variable (B : Block) (hn : Nonempty B.A) (F : B.A → Table B)

/-- Column mass guaranteed regardless of the tested label. -/
def lower (a : B.A) := univ.inf' (univ_nonempty_iff.mpr hn) (fun s => marginal B (F s) a)

variable {B} {w : B.V → ℝ} {g y : B.A → ℝ} {h m : ℝ}

lemma least (a s : B.A) : lower B hn F a ≤ marginal B (F s) a :=
  inf'_le _ (mem_univ s)

lemma largest (a : B.A) (hg : ∀ s, g a ≤ marginal B (F s) a) :
    g a ≤ lower B hn F a :=
  le_inf' _ _ fun s _ => hg s

lemma replace (hf : ∀ s, Covers B s w g h (F s)) :
    ∀ s, Covers B s w (lower B hn F) h (F s) := by
  intro s
  refine ⟨(hf s).toAssign,fun a => least hn F a s,fun U => ?_⟩
  refine le_trans (add_le_add le_rfl (sum_le_sum fun a _ => ?_)) ((hf s).cut U)
  exact sub_le_sub_left (largest hn F a (fun u => (hf u).output a)) _

variable {F}

theorem exact (hw : ∀ i, 0 ≤ w i) (hy : ∀ a, 0 ≤ y a) :
    (∃ g, Common B true (fine B) w h g ∧ m ≤ dot g y) ↔
    ∃ F : B.A → Table B, (∀ s, Covers B s w (lower B hn F) h (F s)) ∧
      m ≤ dot (lower B hn F) y := by
  constructor
  · rintro ⟨q,hq,hm⟩
    choose F hf using fun s : B.A => (CutSparse.covers_iff hw).mpr (hq.2 {s} ⟨s,rfl⟩)
    refine ⟨F,replace hn F hf,hm.trans (sum_le_sum fun a _ => ?_)⟩
    exact mul_le_mul_of_nonneg_right (largest hn F a (fun u => (hf u).output a)) (hy a)
  rintro ⟨F,hf,hm⟩
  refine ⟨lower B hn F,⟨fun a => ?_,?_⟩,hm⟩
  · exact le_inf' _ _ fun s _ => sum_nonneg fun i _ => (hf s).nn _ _
  rintro _ ⟨s,rfl⟩
  exact (CutSparse.covers_iff hw).mp ⟨F s,hf s⟩

theorem target : SparseCover.Uniform (5/12) ↔
    ∀ (P : Block) (ne : Nonempty P.A), ∃ F : P.A → Table P,
      (∀ s, Covers P s P.w (lower P ne F) 1 (F s)) ∧
      7/2 * P.W - 15/4 * P.T ≤ dot (lower P ne F) (t P (original P)) := by
  rw [SparseFine.target]
  refine forall_congr' fun P => forall_congr' fun ne => exact ne P.w0 (fun a => ?_)
  exact sum_nonneg fun i _ => mul_nonneg (P.w0 _) (by split <;> norm_num)

end TopKVoting.CutFloor
