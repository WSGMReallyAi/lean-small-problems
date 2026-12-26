module

public import LeanSmallProblems.FairScarfClosed
import Mathlib.Tactic.Linarith

/-! Pass from finite selections to a single point for all colours. -/
@[expose] public section
namespace FairMany.Scarf
open Set
variable {I : Type*} [Fintype I] {M : ℕ}

omit [Fintype I] in
lemma every_closed {T J : Type*} [TopologicalSpace T] {P : T → J → Prop}
    (a : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter a

variable {C : I → Set (I → ℝ)}

theorem near_closed (h : ∀ i, IsClosed (C i)) (e : ℝ) :
    IsClosed (Near C e) := by
  unfold Near
  simp only [ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact every_closed fun i ↦ (h i).preimage (continuous_apply i)
  refine IsClosed.inter ?_ ?_
  · apply every_closed
    intro i
    apply every_closed
    intro j
    apply every_closed
    intro l
    have d : Continuous fun x : I → I → ℝ ↦ x j l :=
      (continuous_apply l).comp (continuous_apply j)
    exact isClosed_le ((continuous_apply l).comp (continuous_apply i)) (d.add_const e)
  exact every_closed fun i ↦ isClosed_le (continuous_finsetSum _
    (fun l _ ↦ (continuous_apply l).comp (continuous_apply i))) continuous_const

omit [Fintype I] in
lemma zero_limit {X : Type*} [TopologicalSpace X] [T2Space X] (A : ℝ → Set X)
    (mono : Monotone A) (c : ∀ e, 0 < e → IsCompact (A e))
    (p : ∀ e, 0 < e → (A e).Nonempty) : ∃ x, ∀ e, 0 < e → x ∈ A e := by
  let T := {e : ℝ // 0 < e}
  let : Nonempty T := ⟨⟨1,one_pos⟩⟩
  let S (e : T) := A e
  have v : Directed (· ⊇ ·) S :=
    fun i j ↦ ⟨⟨min i.val j.val,lt_min i.property j.property⟩,mono (min_le_left _ _),
      mono (min_le_right _ _)⟩
  obtain ⟨x,g⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S v
    (fun e ↦ p _ e.property) (fun e ↦ c _ e.property) (fun e ↦ (c _ e.property).isClosed)
  exact ⟨x,fun e t ↦ mem_iInter.mp g ⟨e,t⟩⟩

omit [Fintype I] in
lemma eps {a b : ℝ} (h : ∀ e, 0 < e → a ≤ b + e) : a ≤ b := by
  by_contra! d
  have := h ((a-b)/2) (by linarith)
  linarith

lemma roof_compact : IsCompact {w : I → ℝ | Roof w} :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
    roof_closed (fun _ h i _ ↦ h.1 i)

theorem common [Nonempty I] (h : ∀ i, IsClosed (C i))
    (b : ∀ i, ∀ w ∈ C i, Roof w)
    (a : ∀ w, Roof w → ∃ i, w ∈ C i ∧ 0 < w i) :
    ∃ w : I → ℝ, Roof w ∧ ∑ i, w i = 1 ∧ ∀ i, w ∈ C i := by
  have c (i) : IsCompact (C i) := roof_compact.of_isClosed_subset (h i) (b i)
  have v : Monotone (Near C) := by
    intro e f k x y
    exact ⟨y.1,fun i j l ↦ (y.2.1 i j l).trans (by linarith),
      fun i ↦ (y.2.2 i).trans (by linarith)⟩
  obtain ⟨x,t⟩ := zero_limit _ v
    (fun e _ ↦ (isCompact_univ_pi c).of_isClosed_subset (near_closed h e)
      (fun _ z i _ ↦ z.1 i)) (fun _ p ↦ approx a p)
  obtain ⟨r⟩ := (inferInstance : Nonempty I)
  have d (i j) : x i = x j := by
    funext l
    exact le_antisymm (eps fun e p ↦ (t e p).2.1 i j l)
      (eps fun e p ↦ (t e p).2.1 j i l)
  have q (i) : x r ∈ C i := by rw [d r i]; exact (t _ one_pos).1 i
  exact ⟨x r,b _ _ (q r),le_antisymm (eps fun e p ↦ (t e p).2.2 r) (b _ _ (q r)).2,q⟩

end FairMany.Scarf
