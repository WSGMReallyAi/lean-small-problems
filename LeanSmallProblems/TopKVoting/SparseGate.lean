module

public import LeanSmallProblems.TopKVoting.SparseRegions

/-! # One price vector for every zero and every voter subset

A positive price is backed by a tight prefix cut. If a common column
price exceeds the cost of a voter, the cut at the target on that
voter has to lie strictly before the column. This gives a simultaneous
inequality for all tails, with no common order on the voters.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseGate
open SparseGreedy

variable {A V : Type} [Fintype A] [Fintype V]

open scoped Classical in
def prefixSet (R : A → Finset V) (k : V → A → ℕ) (a : A) (B : Finset V) :=
  univ.filter fun b => ∃ i ∈ B, i ∈ R b ∧ k i b ≤ k i a

variable {R : A → Finset V} {k : V → A → ℕ} {w : V → ℝ} {h : ℝ}

omit [Fintype V] in
lemma mem_prefix {a b : A} {B : Finset V} : b ∈ prefixSet R k a B ↔
    ∃ i ∈ B, i ∈ R b ∧ k i b ≤ k i a := by
  classical
  simp [prefixSet]

omit [Fintype V] in
lemma self_prefix {a : A} {B : Finset V} (hs : B ⊆ R a) (hb : B.Nonempty) :
    a ∈ prefixSet R k a B := by
  obtain ⟨i,hi⟩ := hb
  exact mem_prefix.mpr ⟨i,hi,hs hi,le_rfl⟩

structure Gate (R : A → Finset V) (k : V → A → ℕ) (w : V → ℝ) (h : ℝ) where
  q : A → ℝ
  S : A → Finset V
  q0 : ∀ a, 0 ≤ q a
  sub : ∀ a, S a ⊆ R a
  pay : ∀ a B, B ⊆ R a → (∑ i ∈ B, w i) ≤ h + ∑ b ∈ prefixSet R k a B, q b
  tight : ∀ a, 0 < q a → h + (∑ b ∈ prefixSet R k a (S a), q b) = ∑ i ∈ S a, w i

namespace Gate
variable (G : Gate R k w h)

def P (a : A) := prefixSet R k a (G.S a)

omit [Fintype V] in
lemma history : History G.S G.P k := by
  intro i a b ha hb hab
  exact mem_prefix.mpr ⟨i,hb,G.sub a ha,hab⟩

omit [Fintype V] in
lemma fits : Fits G.S G.P w h G.q := fun a ha => (G.tight a ha).le

omit [Fintype V] in
lemma self (hh : 0 < h) {a : A} (ha : 0 < G.q a) : a ∈ G.P a :=
  self_of_fit G.fits G.history G.q0 hh ha

theorem total (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (hW : h ≤ ∑ i, w i) :
    h + (∑ a, G.q a) ≤ ∑ i, w i :=
  reserve G.history hw G.q0 G.fits hh hW

omit [Fintype V] in
/-- Hall bound. A threshold may be an arbitrary subset of the columns. -/
theorem cut [Finite V] (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (s : A) (L : Finset A) (N : Finset V)
    (cover : ∀ a ∈ L, ∀ i ∈ R a, i ∉ N → i ∈ R s ∧ k i s < k i a) :
    ∑ a ∈ L, G.q a ≤ ∑ i ∈ N, w i := by
  classical
  let := Fintype.ofFinite V
  let x (a : A) := if a ∈ L then G.q a else 0
  let v (i : V) := if i ∈ N then w i else 0
  have hx (a) : 0 ≤ x a := by unfold x; split <;> first | exact G.q0 _ | exact le_rfl
  have hv (i) : 0 ≤ v i := by unfold v; split <;> first | exact hw _ | exact le_rfl
  have hx' (a) (ha : 0 < x a) : a ∈ L ∧ 0 < G.q a := by
    unfold x at ha
    split at ha
    · exact ⟨by assumption,ha⟩
    exact False.elim (lt_irrefl _ ha)
  have hf : Fits G.S G.P v 0 x := by
    intro a ha
    obtain ⟨haL,hqa⟩ := hx' a ha
    have hb (i) (hi : i ∈ G.S a \ N) : i ∈ R s ∧ k i s < k i a :=
      cover a haL i (G.sub a (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
    have hsub : prefixSet R k s (G.S a \ N) ⊆ G.P a \ L := by
      intro b hmem
      obtain ⟨i,hi,hiR,hk⟩ := mem_prefix.mp hmem
      exact mem_sdiff.mpr ⟨mem_prefix.mpr
        ⟨i,(mem_sdiff.mp hi).1,hiR,hk.trans (hb i hi).2.le⟩,
        fun hl => (cover b hl i hiR (mem_sdiff.mp hi).2).2.not_ge hk⟩
    have hp := (G.pay s _ (fun _ hi => (hb _ hi).1 : G.S a \ N ⊆ R s)).trans
      (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => G.q0 b))
    have he : h + (∑ b ∈ G.P a, G.q b) = ∑ i ∈ G.S a, w i := G.tight a hqa
    rw [zero_add]
    simp only [x,v,← sum_filter,filter_mem_eq_inter]
    linarith only [he,hp,sum_inter_add_sum_sdiff (G.P a) L G.q,
      sum_inter_add_sum_sdiff (G.S a) N w]
  have hq := amount G.history hv hx hf (fun a ha => G.self hh (hx' a ha).2)
  simpa only [x,v,← sum_filter,filter_mem_eq_inter,univ_inter] using hq

theorem tail (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (s : A) (X : A → ℝ) (I : V → ℝ)
    (front : ∀ i a, i ∈ R a → (i ∉ R s ∨ k i a ≤ k i s) → X a ≤ I i) (z : ℝ) :
    ∑ a ∈ univ.filter (fun a => z ≤ X a), G.q a ≤
      ∑ i ∈ univ.filter (fun i => z ≤ I i), w i := by
  apply G.cut hw hh s
  intro a ha i hi hn
  have hx : ¬ (i ∉ R s ∨ k i a ≤ k i s) :=
    fun he => hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans (front i a hi he)⟩)
  push Not at hx
  exact hx

end Gate
end TopKVoting.SparseGate
