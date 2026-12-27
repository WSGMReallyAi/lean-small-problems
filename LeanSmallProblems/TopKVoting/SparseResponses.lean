module

public import LeanSmallProblems.TopKVoting.SparseAllowance
import LeanSmallProblems.TopKVoting.FixedPoint.Brouwer

/-! # Simultaneous prefix prices with an arbitrary allowance matrix -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseResponses
open SparseGate SparseAllowance

variable {A V : Type} [Fintype A] (R : A → Finset V) (k : V → A → ℕ)
  (w : V → ℝ) (r : A → V → ℝ)

open scoped Classical in
def need (a : A) (B : Finset V) (q : A → ℝ) : ℝ :=
  (∑ i ∈ B, (w i - r a i)) - ∑ b ∈ (prefixSet R k a B).erase a, q b

def response (q : A → ℝ) (a : A) : ℝ :=
  max 0 (((R a).powerset.sup' (powerset_nonempty _) (need R k w r a)) q)

lemma response_at (q : A → ℝ) (a : A) :
    response R k w r q a =
      max 0 ((R a).powerset.sup' (powerset_nonempty _) (fun B => need R k w r a B q)) := by
  rw [response,Finset.sup'_apply]

theorem continuous_response : Continuous (response R k w r) := by
  apply continuous_pi
  intro a
  exact continuous_const.max (Continuous.finset_sup' (powerset_nonempty (R a))
    fun B _ => (continuous_const.sub (continuous_finsetSum _ fun b _ => continuous_apply b)))

variable {R k w r}

theorem equilibrium [Finite V] (hw : ∀ i, 0 ≤ w i) (hr : ∀ a i, 0 ≤ r a i)
    (R : A → Finset V) (k : V → A → ℕ) :
    ∃ q : A → ℝ, (∀ a, 0 ≤ q a) ∧ response R k w r q = q := by
  let := Fintype.ofFinite V
  let W : A → ℝ := fun _ => ∑ i, w i
  have hW : 0 ≤ W := fun _ => sum_nonneg fun i _ => hw i
  have hm : Set.MapsTo (response R k w r) (Set.Icc 0 W) (Set.Icc 0 W) := by
    intro q hq
    refine ⟨fun a => le_max_left _ _,fun a => ?_⟩
    rw [response_at]
    refine max_le (hW a) (sup'_le _ _ fun B _ => ?_)
    exact (sub_le_self _ (sum_nonneg fun b _ => hq.1 b)).trans
      ((sum_le_sum fun i _ => sub_le_self _ (hr a i)).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => hw i))
  obtain ⟨q,hq,he⟩ := FixedPoint.brouwer isCompact_Icc (convex_Icc _ _)
    (Set.nonempty_Icc.mpr hW) (continuous_response R k w r).continuousOn hm
  exact ⟨q,hq.1,he⟩

def Tight (G : Prices R k w) (r : A → V → ℝ) :=
  (∀ s, Covers R k w s G.q (r s)) ∧
    ∀ a, 0 < G.q a → (∑ b ∈ G.P a, G.q b) = ∑ i ∈ G.S a, (w i - r a i)

theorem of_equilibrium (hr : ∀ a i, 0 ≤ r a i) {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (he : response R k w r q = q) : ∃ G : Prices R k w, G.q = q ∧ Tight G r := by
  classical
  have paid (a : A) : Covers R k w a q (r a) := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl|hn
    · rw [sum_empty]
      exact sum_nonneg fun b _ => hq b
    have ho := congrFun he a
    rw [response_at] at ho
    have hv : need R k w r a B q ≤ q a :=
      (le_sup' (fun B => need R k w r a B q) (mem_powerset.mpr hB)).trans
        ((le_max_right _ _).trans_eq ho)
    unfold need at hv
    linarith only [hv,sum_erase_add _ q (self_prefix (k := k) hB hn)]
  have choice (a : A) : ∃ B ⊆ R a, 0 < q a →
      B.Nonempty ∧ (∑ b ∈ prefixSet R k a B, q b) = ∑ i ∈ B, (w i - r a i) := by
    obtain ⟨B,hB,hm⟩ := exists_mem_eq_sup' (powerset_nonempty (R a))
      (fun B => need R k w r a B q)
    have hb := mem_powerset.mp hB
    refine ⟨B,hb,fun ha => ?_⟩
    have ho := congrFun he a
    rw [response_at,hm] at ho
    have hp : 0 < need R k w r a B q := (lt_max_iff.mp (ha.trans_eq ho.symm)).resolve_left
      (lt_irrefl _)
    rw [max_eq_right hp.le] at ho
    have hn : B.Nonempty := by
      by_contra! hem
      unfold need at hp
      rw [hem,sum_empty] at hp
      exact hp.not_ge (sub_nonpos.mpr (sum_nonneg fun b _ => hq b))
    unfold need at ho
    refine ⟨hn,?_⟩
    linarith only [ho,sum_erase_add _ q (self_prefix (k := k) hb hn)]
  choose S hs hr' using choice
  have fit a ha := (hr' a ha).2.le.trans (sum_le_sum fun i _ => sub_le_self _ (hr a i))
  exact ⟨⟨q,S,hq,hs,fun a ha => (hr' a ha).1,fit⟩,rfl,paid,fun a ha => (hr' a ha).2⟩

theorem exists_tight [Finite V] (hw : ∀ i, 0 ≤ w i) (hr : ∀ a i, 0 ≤ r a i)
    (R : A → Finset V) (k : V → A → ℕ) : ∃ G : Prices R k w, Tight G r := by
  obtain ⟨q,hq,he⟩ := equilibrium hw hr R k
  obtain ⟨G,_,hg⟩ := of_equilibrium hr hq he
  exact ⟨G,hg⟩

end TopKVoting.SparseResponses
