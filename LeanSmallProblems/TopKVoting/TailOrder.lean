module

public import LeanSmallProblems.TopKVoting.Optimum

/-! # Ordinal tails for reports with incomparable pairs

Adapted from Yitao Zheng, Metric distortion of uniform voting lists and
distinct committees, §2.1 (doi:10.5281/zenodo.25117691). Color pairs that
are often incomparable before ordering by score. No sampling assumptions.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.TailOrder

variable {A : Type} {S : Finset A} {r : ℕ}

open Classical in
/-- Only a bound on the number of conflicts at each name is required. -/
theorem color (bad : A → A → Prop) (symm : ∀ ⦃a b⦄, bad a b → bad b a)
    (bound : ∀ a ∈ S, (S.filter (bad a)).card < r) (hr : 0 < r) :
    ∃ f : A → Fin r, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a = f b → ¬ bad a b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hr⟩, by simp⟩
  | @insert x S hx ih =>
    have sub (a) : S.filter (bad a) ⊆ (insert x S).filter (bad a) :=
      filter_subset_filter _ (subset_insert _ _)
    obtain ⟨f,hf⟩ := ih fun a ha =>
      lt_of_le_of_lt (card_le_card (sub a)) (bound a (mem_insert_of_mem ha))
    have hc : ((S.filter (bad x)).image f).card < (univ : Finset (Fin r)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans (card_le_card (sub x)))
        (bound x (mem_insert_self _ _))
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hc
    let g := Function.update f x i
    have other {a} (ha : a ∈ S) : g a = f a :=
      Function.update_of_ne (ne_of_mem_of_not_mem ha hx) _ _
    have sep {a} (ha : a ∈ S) (he : g x = g a) (h : bad x a) : False := by
      rw [other ha] at he
      apply hi
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,by simpa [g] using he.symm⟩
    refine ⟨g,?_⟩
    intro a hax b hbx hne he h
    rcases mem_insert.mp hax with rfl|ha <;> rcases mem_insert.mp hbx with rfl|hb
    · exact hne rfl
    · exact sep hb he h
    · exact sep ha he.symm (symm h)
    · rw [other ha,other hb] at he
      exact hf _ ha _ hb hne he h

open Classical in
/-- More than half the mass is incomparable on each conflict. -/
theorem degree (bad : A → A → Prop) (mass : A → A → ℝ) (M : ℝ)
    (large : ∀ a ∈ S, ∀ b ∈ S, bad a b → 1 / 2 ≤ mass a b)
    (total : ∀ a ∈ S, ∑ b ∈ S.filter (bad a), mass a b ≤ M)
    (hr : 2 * M < r) (a : A) (ha : a ∈ S) : (S.filter (bad a)).card < r := by
  have h := le_trans (sum_le_sum (s := S.filter (bad a)) (f := fun _ => (1 : ℝ) / 2)
    (fun b hb => large a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2)) (total a ha)
  rw [sum_const,nsmul_eq_mul] at h
  exact_mod_cast (show ((S.filter (bad a)).card : ℝ) < r by linarith)

/-- A reported comparison on at least a quarter of the voter mass.
Here R is twice the distance to a comparator of mean cost one. -/
theorem quarter {V : Type} [Fintype V] (m R : V → ℝ) (U : Finset V)
    (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ R i)
    (ht : ∑ i, m i * R i = 2) (hu : 1 / 4 ≤ ∑ i ∈ U, m i)
    {a b : ℝ} (he : ∀ i ∈ U, a - b ≤ R i) : a ≤ b + 8 := by
  have h : (∑ i ∈ U, m i) * (a - b) ≤ 2 := by
    rw [sum_mul,← ht]
    exact le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hm i))
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun i _ _ => mul_nonneg (hm i) (hr i))
  by_contra! h'
  nlinarith

variable (S : Finset A) (E : A → A → Prop) (h : A → ℝ)
open Classical in
def wins (a : A) := S.filter (E a)

variable (total : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b ∨ E b a)
    (edge : ∀ a ∈ S, ∀ b ∈ S, E a b → h a ≤ h b + 8)
    (irr : ∀ a, ¬ E a a)
include total edge irr in
theorem score {a b : A} (ha : a ∈ S) (hb : b ∈ S)
    (le : (wins S E b).card ≤ (wins S E a).card) : h a ≤ h b + 16 := by
  classical
  by_contra! gt
  have hn : ¬ E a b := fun e => by linarith [edge a ha b hb e]
  have hba := (total a ha b hb (by rintro rfl; linarith)).resolve_left hn
  have sub : wins S E a ⊆ wins S E b := by
    intro c hc
    obtain ⟨hs,he⟩ := mem_filter.mp hc
    have ac := edge a ha c hs he
    exact mem_filter.mpr ⟨hs,(total b hb c hs (by rintro rfl; linarith)).resolve_right
      (fun e => by linarith [edge c hs b hb e])⟩
  have e := eq_of_subset_of_card_le sub le
  have aa : a ∈ wins S E a := e.symm ▸ (show a ∈ wins S E b from mem_filter.mpr ⟨ha,hba⟩)
  exact irr a (mem_filter.mp aa).2

open Classical in
def tail (t : ℝ) := S.filter fun b =>
  ∃ a ∈ S, t < h a ∧ (wins S E b).card ≤ (wins S E a).card

include total edge irr in
theorem sandwich (z : A → ℝ) (R t : ℝ)
    (lo : ∀ a ∈ S, h a - R ≤ z a) (hi : ∀ a ∈ S, z a ≤ h a) :
    tail S E h (t + (16 + R)) ⊆ S.filter (fun b => t < z b) ∧
    S.filter (fun b => t < z b) ⊆ tail S E h t := by
  classical
  constructor
  · intro b hb
    obtain ⟨hs,a,ha,ht,hle⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hs,by linarith [score S E h total edge irr ha hs hle,lo b hs]⟩
  · intro b hb
    obtain ⟨hs,ht⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hs,b,hs,ht.trans_le (hi _ hs),le_rfl⟩

end TopKVoting.TailOrder
