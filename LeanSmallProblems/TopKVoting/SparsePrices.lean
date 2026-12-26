module

public import LeanSmallProblems.TopKVoting.SparseGate
import LeanSmallProblems.TopKVoting.FixedPoint.Brouwer

/-! # Simultaneous tight price cuts by a continuous best response -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePrices
open SparseGate

variable {A V : Type} [Fintype A] (R : A → Finset V) (k : V → A → ℕ)
  (w : V → ℝ) (h : ℝ)

open scoped Classical in
def need (a : A) (B : Finset V) (q : A → ℝ) : ℝ :=
  (∑ i ∈ B, w i) - h - ∑ b ∈ (prefixSet R k a B).erase a, q b

def response (q : A → ℝ) (a : A) : ℝ :=
  max 0 (((R a).powerset.sup' (powerset_nonempty _) (need R k w h a)) q)

lemma response_at (q : A → ℝ) (a : A) :
    response R k w h q a =
      max 0 ((R a).powerset.sup' (powerset_nonempty _) (fun B => need R k w h a B q)) := by
  rw [response,Finset.sup'_apply]

theorem continuous_response : Continuous (response R k w h) := by
  apply continuous_pi
  intro a
  exact continuous_const.max (Continuous.finset_sup' (powerset_nonempty (R a))
    fun B _ => (continuous_const.sub (continuous_finsetSum _ fun b _ => continuous_apply b)))

variable {R k w h}

theorem equilibrium [Finite V] (hw : ∀ i, 0 ≤ w i) (hh : 0 ≤ h)
    (R : A → Finset V) (k : V → A → ℕ) :
    ∃ q : A → ℝ, (∀ a, 0 ≤ q a) ∧ response R k w h q = q := by
  let := Fintype.ofFinite V
  let W : A → ℝ := fun _ => ∑ i, w i
  have hW : 0 ≤ W := fun _ => sum_nonneg fun i _ => hw i
  have hm : Set.MapsTo (response R k w h) (Set.Icc 0 W) (Set.Icc 0 W) := by
    intro q hq
    refine ⟨fun a => le_max_left _ _,fun a => ?_⟩
    rw [response_at]
    refine max_le (hW a) (sup'_le _ _ fun B _ => ?_)
    exact (sub_le_self _ (sum_nonneg fun b _ => hq.1 b)).trans ((sub_le_self _ hh).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => hw i))
  obtain ⟨q,hq,he⟩ := FixedPoint.brouwer isCompact_Icc (convex_Icc _ _)
    (Set.nonempty_Icc.mpr hW) (continuous_response R k w h).continuousOn hm
  exact ⟨q,hq.1,he⟩

theorem gate_of_equilibrium (hh : 0 ≤ h) {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (he : response R k w h q = q) : ∃ G : Gate R k w h, G.q = q := by
  classical
  have paid (a : A) (B : Finset V) (hB : B ⊆ R a) :
      (∑ i ∈ B, w i) ≤ h + ∑ b ∈ prefixSet R k a B, q b := by
    rcases B.eq_empty_or_nonempty with rfl|hn
    · rw [sum_empty]
      exact add_nonneg hh (sum_nonneg fun b _ => hq b)
    have ho := congrFun he a
    rw [response_at] at ho
    have hv : need R k w h a B q ≤ q a :=
      (le_sup' (fun B => need R k w h a B q) (mem_powerset.mpr hB)).trans
        ((le_max_right _ _).trans_eq ho)
    unfold need at hv
    linarith only [hv, sum_erase_add _ q (self_prefix (k := k) hB hn)]
  have choice (a : A) : ∃ B ⊆ R a, 0 < q a →
      h + (∑ b ∈ prefixSet R k a B, q b) = ∑ i ∈ B, w i := by
    obtain ⟨B,hB,hm⟩ := exists_mem_eq_sup' (powerset_nonempty (R a))
      (fun B => need R k w h a B q)
    have hb := mem_powerset.mp hB
    refine ⟨B,hb,fun ha => ?_⟩
    have ho := congrFun he a
    rw [response_at,hm] at ho
    have hp : 0 < need R k w h a B q := (lt_max_iff.mp (ha.trans_eq ho.symm)).resolve_left
      (lt_irrefl _)
    rw [max_eq_right hp.le] at ho
    have hn : B.Nonempty := by
      by_contra! hem
      unfold need at hp
      have hu := sum_nonneg (s := (prefixSet R k a B).erase a) fun b _ => hq b
      rw [hem,sum_empty] at hp
      rw [hem] at hu
      linarith
    unfold need at ho
    linarith only [ho,sum_erase_add _ q (self_prefix (k := k) hb hn)]
  choose S hs hr using choice
  exact ⟨⟨q,S,hq,hs,paid,hr⟩,rfl⟩

theorem exists_gate [Finite V] (hw : ∀ i, 0 ≤ w i) (hh : 0 ≤ h)
    (R : A → Finset V) (k : V → A → ℕ) : Nonempty (Gate R k w h) := by
  obtain ⟨q,hq,he⟩ := equilibrium hw hh R k
  obtain ⟨G,_⟩ := gate_of_equilibrium hh hq he
  exact ⟨G⟩

end TopKVoting.SparsePrices
