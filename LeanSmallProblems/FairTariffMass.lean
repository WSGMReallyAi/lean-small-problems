module

public import LeanSmallProblems.FairTariffCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Below the common floor allocations are inadmissible. Above it,
charge only those coordinates still exactly at the floor. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

open Classical in
noncomputable def charge (u : I → Set G → R) (F : I → Set G)
    (v : I → ℝ) (i : I) (A : Set G) : ℝ :=
  if u i A = u i (F i) then v i else 0

lemma charge_eq (h : u i A = u i (F i)) :
    charge u F v i A = v i := by simp [charge,h]

lemma charge_high (h : u i (F i) < u i A) :
    charge u F v i A = 0 := by simp [charge,h.ne']

lemma charge_pos (d : ∀ i, 0 ≤ v i) (i : I) (A : Set G) : 0 ≤ charge u F v i A := by
  unfold charge
  split
  · exact d i
  exact le_rfl

structure Pattern (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (F : I → Set G) (V : I → I → Set G) : Prop where
  rows : ∀ i, Row u P (V i) i
  base : ∀ i, Meets u F (V i)
  hit : ∀ j, ∃ i, u j (V i j) = u j (F j)

theorem Pattern.live (s : Pattern u P F V) : Live u F := by
  intro j
  obtain ⟨i,h⟩ := s.hit j
  rw [← h]
  exact (s.rows i).2.2.1 j

lemma patterns [Finite I] [Nonempty I] (h : ∀ i, Row u P (V i) i) :
    ∃ F, Pattern u P F V := by
  have d (j : I) : ∃ i, ∀ r, u j (V i j) ≤ u j (V r j) := by
    obtain ⟨i,_,q⟩ := Set.Finite.exists_minimalFor (fun i ↦ u j (V i j)) univ
      (by toFinite_tac) univ_nonempty
    exact ⟨i,fun r ↦ le_of_not_gt fun f ↦ f.not_ge (q (mem_univ r) f.le)⟩
  choose f g using d
  exact ⟨fun i ↦ V (f i) i,h,fun i j ↦ g j i,fun j ↦ ⟨f j,rfl⟩⟩

variable [Fintype I]

noncomputable def mass (u : I → Set G → R) (F : I → Set G) (v : I → ℝ)
    (X : I → Set G) : ℝ := ∑ i, charge u F v i (X i)

lemma continuous_mass (u : I → Set G → R) (F X : I → Set G) :
    Continuous fun v ↦ mass u F v X := by
  classical
  apply continuous_finsetSum
  intro i _
  by_cases h : u i (X i) = u i (F i)
  · simp only [charge,h,ite_true]
    exact continuous_apply i
  simp only [charge,ite_eq_right h]
  exact continuous_const

def Rate (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G) (e : ℝ) :=
  {v : I → ℝ | (∀ i, v i ∈ Icc 0 1) ∧ (∀ i, mass u F v (V i) ≤ 1) ∧
    ∀ Y, Feasible Y → Meets u F Y → 1 ≤ mass u F v Y + e}

theorem rate_compact (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G) (e : ℝ) :
    IsCompact (Rate u F V e) := by
  have c : IsCompact (univ.pi fun _ : I ↦ Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine c.of_isClosed_subset ?_ (fun _ h i _ ↦ h.1 i)
  unfold Rate
  simp only [ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact every_closed fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  refine IsClosed.inter ?_ ?_
  · exact every_closed fun i ↦ isClosed_le (continuous_mass _ _ _) continuous_const
  refine every_closed fun Y ↦ ?_
  apply when_closed
  apply when_closed
  exact isClosed_le continuous_const ((continuous_mass _ _ _).add_const _)

theorem rate_mono (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G) :
    Monotone (Rate u F V) :=
  fun _ _ t _ h ↦ ⟨h.1,h.2.1,fun Y d g ↦ (h.2.2 Y d g).trans (add_le_add le_rfl t)⟩

end FairMany.Tariff
