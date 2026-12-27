module

public import LeanSmallProblems.TopKVoting.SparseOffers
public import LeanSmallProblems.TopKVoting.SparseRegroup

/-! # Strong duality with arbitrary information about the zero label -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseCoalitions
open SparseOffers SparseBatch SparseBlock

variable (B : Block) (r : Bool) (K : Set (Finset B.A))
  (w : B.V → ℝ) (h : ℝ) (g t : B.A → ℝ) (m : ℝ)

def component (X p : B.A → ℝ) (I : B.V → ℝ) : Offer B.A :=
  (fun a => X a - ∑ s, p s, (∑ i, w i * I i) + (h - ∑ i, w i) * ∑ s, p s)

def offers : Set (Offer B.A) :=
  {y | ∃ U ∈ K, ∃ (X p : B.A → ℝ) (I : B.V → ℝ),
    (∀ a, 0 ≤ X a) ∧ (∀ a, 0 ≤ p a) ∧ (∀ i d, score B r U X p i d ≤ I i) ∧
    component B w h X p I = y}

def capacity (_ : B.A) := h + (∑ a, g a) - ∑ i, w i

def Common := (∀ a, 0 ≤ g a) ∧
  SparseRegroup.Uniform B r w g (capacity B w h g) K

lemma identity (X p : B.A → ℝ) (I : B.V → ℝ) :
    dot g (component B w h X p I).1 ≤ (component B w h X p I).2 ↔
    ∑ a, g a * X a ≤ (∑ i, w i * I i) + ∑ s, capacity B w h g s * p s := by
  simp only [dot,component,capacity,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum]
  constructor <;> intro h1 <;> linarith only [h1]

lemma prices (hw : ∀ i, 0 ≤ w i) :
    Priced (offers B r K w h) g ↔ Common B r K w h g := by
  unfold Common SparseRegroup.Uniform
  simp_rw [flow_iff _ _ _ _ _ _ hw]
  constructor
  · rintro ⟨hg,ht⟩
    refine ⟨hg,fun U hU X p hX hp I hI => ?_⟩
    exact (identity B w h g X p I).mp (ht _ ⟨U,hU,X,p,I,hX,hp,hI,rfl⟩)
  rintro ⟨hg,ht⟩
  refine ⟨hg,?_⟩
  rintro _ ⟨U,hU,X,p,I,hX,hp,hI,rfl⟩
  exact (identity B w h g X p I).mpr (ht U hU X p hX hp I hI)

lemma flat (hn : K.Nonempty) {x : ℝ} (hx : 0 ≤ x) :
    (fun _ => x, (∑ i, w i) * x) ∈ offers B r K w h := by
  obtain ⟨U,hU⟩ := hn
  refine ⟨U,hU,fun _ => x,0,fun _ => x,fun _ => hx,fun _ => le_rfl,?_,?_⟩
  · rw [score_le]
    simp [hx]
  simp [component,sum_mul]

lemma reachable (hn : K.Nonempty) :
    ∃ y, Mix (offers B r K w h) y ∧ t ≤ y.1 := by
  let x := ∑ a, max 0 (t a)
  have hx : 0 ≤ x := sum_nonneg fun a _ => le_max_left _ _
  refine ⟨_,.atom (flat B r K w h hn hx),fun a => ?_⟩
  exact (le_max_right _ _).trans
    (single_le_sum (f := fun a => max 0 (t a)) (fun _ _ => le_max_left _ _) (mem_univ a))

/-- The relay switch, the fee, groups of labels, weights and target
columns can all be chosen independently. -/
theorem dual (hn : K.Nonempty) (hw : ∀ i, 0 ≤ w i) :
    Lower (offers B r K w h) t m ↔
      ∃ g, Common B r K w h g ∧ m ≤ dot g t := by
  rw [SparseOffers.exact_iff ⟨_,flat B r K w h hn zero_le_one,fun _ => one_pos⟩
    (reachable B r K w h t hn)]
  simp_rw [prices B r K w h _ hw]

variable {B r K w h t m g}

theorem refine_groups {L : Set (Finset B.A)} (hn : K.Nonempty) (hl : L.Nonempty)
    (hw : ∀ i, 0 ≤ w i) (href : ∀ T ∈ L, ∃ U ∈ K, T ⊆ U)
    (ha : Lower (offers B r K w h) t m) : Lower (offers B r L w h) t m := by
  obtain ⟨q,⟨hq,hf⟩,ht⟩ := (dual _ _ _ _ _ _ _ hn hw).mp ha
  exact (dual _ _ _ _ _ _ _ hl hw).mpr
    ⟨q,⟨hq,SparseRegroup.refine_groups hf href⟩,ht⟩

end TopKVoting.SparseCoalitions
