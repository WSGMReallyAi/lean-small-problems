module

public import LeanSmallProblems.TopKVoting.SparseCoalitions

/-! # The exact model behind the scalar prefix calculation -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseScalar
open SparseBatch SparseOffers SparseCoalitions SparseBlock

variable (B : Block) (r : Bool) (w : B.V → ℝ) (h : ℝ) (t : B.A → ℝ) (m : ℝ)

def preceding (p : B.A → ℝ) (i : B.V) (a : B.A) :=
  ∑ s, if B.key i a < B.key i s then p s else 0

def totalCost (e : B.V → ℝ) (p : B.A → ℝ) := (∑ i, w i * e i) + h * ∑ s, p s

def scalar := ∀ (e : B.V → ℝ) (p : B.A → ℝ),
  (∀ i, 0 ≤ e i) → (∀ a, 0 ≤ p a) →
  (∀ i a, 0 < B.key i a → t a ≤ e i + preceding B p i a) →
  m ≤ totalCost B w h e p

def Aggregate (y : Offer B.A) := ∃ (e : B.V → ℝ) (p : B.A → ℝ), (∀ s, 0 ≤ p s) ∧
  (∀ i a, 0 < B.key i a → y.1 a ≤ e i + preceding B p i a) ∧
  totalCost B w h e p = y.2

variable {B r w h t m} {K : Set (Finset B.A)} {y z : Offer B.A}

lemma atom (hy : y ∈ offers B r K w h) : Aggregate B w h y := by
  obtain ⟨U,_,X,p,I,_,hp,hI,rfl⟩ := hy
  refine ⟨fun i => I i - ∑ s, p s,p,hp,?_,?_⟩
  · intro i a ha
    have ht := ((score_le B r U X p I).mp hI).2.1 i a ha
    have hs : (∑ s ∈ U, if B.key i a < B.key i s then p s else 0) ≤ preceding B p i a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => by
        split <;> [apply hp; exact le_rfl])
    simp only [component]
    linarith only [ht,hs]
  simp only [totalCost,component,mul_sub,sum_sub_distrib,← sum_mul]
  ring

lemma Aggregate.plus (hy : Aggregate B w h y) (hz : Aggregate B w h z) :
    Aggregate B w h (y+z) := by
  obtain ⟨e,p,hp,he,hy⟩ := hy
  obtain ⟨f,q,hq,hf,hz⟩ := hz
  refine ⟨e+f,p+q,fun s => add_nonneg (hp s) (hq s),?_,?_⟩
  · intro i a ha
    have hh : preceding B (p+q) i a = preceding B p i a + preceding B q i a := by
      unfold preceding
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by simp [ite_add_ite]
    rw [Prod.fst_add,Pi.add_apply,Pi.add_apply,hh,add_add_add_comm]
    exact add_le_add (he i a ha) (hf i a ha)
  rw [Prod.snd_add,← hy,← hz]
  simp only [totalCost,Pi.add_apply,mul_add,sum_add_distrib]
  ring

lemma Aggregate.scale {l : ℝ} (hy : Aggregate B w h y) (hl : 0 ≤ l) :
    Aggregate B w h (l • y) := by
  obtain ⟨e,p,hp,he,hy⟩ := hy
  refine ⟨l • e,l • p,fun s => mul_nonneg hl (hp s),?_,?_⟩
  · intro i a ha
    have hh : preceding B (l • p) i a = l * preceding B p i a := by
      simp only [preceding,Pi.smul_apply,smul_eq_mul,mul_sum,mul_ite,mul_zero]
    rw [Prod.smul_fst,Pi.smul_apply,Pi.smul_apply,hh,smul_eq_mul,smul_eq_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left (he i a ha) hl
  rw [Prod.smul_snd,← hy,smul_eq_mul]
  simp only [totalCost,Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) l,← mul_sum]
  ring

lemma aggregate (hy : Mix (offers B r K w h) y) : Aggregate B w h y := by
  induction hy with
  | zero => exact ⟨0,0,fun _ => le_rfl,by simp [preceding],by simp [totalCost]⟩
  | atom ha => exact atom ha
  | plus _ _ ih ih' => exact ih.plus ih'
  | scale hr _ ih => exact ih.scale hr

theorem extend (ht : ∀ a, 0 ≤ t a) (hs : scalar B w h t m) :
    Lower (offers B r K w h) t m := by
  intro y hy hh
  obtain ⟨e,p,hp,he,eq⟩ := aggregate hy
  rw [← eq]
  refine hs e p (fun i => ?_) hp (fun i a ha => (hh a).trans (he i a ha))
  obtain ⟨a,ha,hf⟩ := B.first i
  have hn := (ht a).trans ((hh a).trans (he i a ha))
  simpa [preceding,not_lt.mpr (hf _)] using hn

lemma lift (r : Bool) (ht : ∀ a, 0 ≤ t a) (e : B.V → ℝ) (p : B.A → ℝ)
    (he : ∀ i, 0 ≤ e i) (hp : ∀ a, 0 ≤ p a)
    (hh : ∀ i a, 0 < B.key i a → t a ≤ e i + preceding B p i a) :
    (t,totalCost B w h e p) ∈ offers B r {univ} w h := by
  let b := ∑ s, p s
  have hb : 0 ≤ b := sum_nonneg fun s _ => hp s
  refine ⟨univ,rfl,fun a => t a + b,p,fun i => e i + b,fun a => add_nonneg (ht a) hb,
    hp,?_,?_⟩
  · rw [score_le]
    refine ⟨fun i => add_nonneg (he i) hb,fun i a ha => ?_,fun _ i a d ha _ => ?_⟩
    · unfold preceding at hh
      linarith only [hh i a ha]
    have hl : preceding B p i a ≤ b := sum_le_sum fun s _ => by
      split <;> [exact le_rfl; apply hp]
    linarith only [hh i a ha,ht d,hl]
  ext a
  · exact add_sub_cancel_right _ _
  simp only [component,totalCost,mul_add,sum_add_distrib,← sum_mul,b]
  ring

/-- A single group turns arbitrary vector radii into the scalar model.
Even allowing all relays cannot improve a bound under this information restriction. -/
theorem one_group (r : Bool) (ht : ∀ a, 0 ≤ t a) :
    Lower (offers B r {univ} w h) t m ↔ scalar B w h t m := by
  refine ⟨fun hs e p he hp hh => ?_,extend ht⟩
  exact hs _ (.atom (lift r ht e p he hp hh)) le_rfl

theorem one_plan (r : Bool) (hw : ∀ i, 0 ≤ w i) (ht : ∀ a, 0 ≤ t a) :
    scalar B w h t m ↔ ∃ g, Common B r {univ} w h g ∧ m ≤ dot g t := by
  rw [← one_group r ht,dual _ _ _ _ _ _ _ (Set.singleton_nonempty _) hw]

end TopKVoting.SparseScalar
