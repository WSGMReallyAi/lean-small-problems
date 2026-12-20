module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sparse tests for decorated chains

One word among T different words can be singled out using at most
floor(log₂ T) coordinate tests, regardless of the alphabet. Repeated
encodings of that word are handled separately by a weighted sum.
-/

@[expose] public section
namespace HomWords
open Finset
variable {I A : Type*}

private theorem halve (s : Finset (I → A)) (large : 1 < s.card) :
    ∃ (i : I) (a : A) (t : Finset (I → A)), t.Nonempty ∧ 2 * t.card ≤ s.card ∧
      ∀ w, w ∈ t ↔ w ∈ s ∧ w i = a := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact ne (funext h)
  let p := fun w : I → A => w i = x i
  let q := fun w : I → A => w i = y i
  have sub : s.filter q ⊆ s.filter (fun w => ¬p w) := by
    intro w hw
    obtain ⟨hs,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hs, fun h => hi (h.symm.trans he)⟩
  have bound := card_le_card sub
  have add := s.card_filter_add_card_filter_not p
  by_cases h : 2 * (s.filter p).card ≤ s.card
  · exact ⟨i,x i,s.filter p,⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩,h,fun _ => mem_filter⟩
  · exact ⟨i,y i,s.filter q,⟨y, mem_filter.mpr ⟨hy,rfl⟩⟩,by omega,fun _ => mem_filter⟩

theorem isolate (s : Finset (I → A)) (hs : s.Nonempty) :
    ∃ w ∈ s, ∃ J : Finset I, 2 ^ J.card ≤ s.card ∧
      ∀ v ∈ s, (∀ i ∈ J, v i = w i) → v = w := by
  classical
  by_cases h : 1 < s.card
  · obtain ⟨i,a,t,ht,half,eq⟩ := halve s h
    have lt : t.card < s.card := by omega
    obtain ⟨w,hw,J,small,sep⟩ := isolate t ht
    obtain ⟨mem,val⟩ := (eq w).mp hw
    refine ⟨w,mem,insert i J,?_,?_⟩
    · calc
        _ ≤ 2 ^ (J.card + 1) := Nat.pow_le_pow_right (by decide) (card_insert_le _ _)
        _ = 2 * 2 ^ J.card := pow_succ' _ _
        _ ≤ _ := (Nat.mul_le_mul_left 2 small).trans half
    · intro v hv agree
      exact sep v ((eq v).mpr ⟨hv,(agree i (mem_insert_self _ _)).trans val⟩)
        (fun j hj => agree j (mem_insert_of_mem hj))
  · obtain ⟨w,hw⟩ := hs
    have pos := card_pos.mpr (show s.Nonempty from ⟨w,hw⟩)
    refine ⟨w,hw,∅,by simpa only [card_empty,pow_zero] using (show 1 ≤ s.card from pos),
      fun v hv _ => ?_⟩
    exact card_le_one.mp (by omega : s.card ≤ 1) v hv w hw
termination_by s.card

/-- Several encodings of one word cause no cancellation if they have one
common nonzero coefficient and strictly positive integer weights. -/
theorem survive {E K : Type*} [DecidableEq (I → A)] [Field K] [CharZero K]
    (s : Finset E) (hs : s.Nonempty)
    (word : E → I → A) (c : (I → A) → K) (w : E → ℕ)
    (nz : ∀ e ∈ s, c (word e) ≠ 0) (pos : ∀ e ∈ s, 0 < w e) :
    ∃ v ∈ s.image word, ∃ J : Finset I, 2 ^ J.card ≤ (s.image word).card ∧
      ∃ t : Finset E, (∀ e, e ∈ t ↔ e ∈ s ∧ ∀ i ∈ J, word e i = v i) ∧
        ∑ e ∈ t, c (word e) * (w e : K) ≠ 0 := by
  classical
  obtain ⟨v,hv,J,bound,sep⟩ := isolate (s.image word) (hs.image _)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  let t := s.filter fun e => ∀ i ∈ J, word e i = word a i
  have ha' : a ∈ t := mem_filter.mpr ⟨ha,fun _ _ => rfl⟩
  refine ⟨word a, mem_image_of_mem _ ha, J, bound, t, fun _ => mem_filter, ?_⟩
  have eq : ∑ e ∈ t, c (word e) * (w e : K) = c (word a) * (↑(∑ e ∈ t, w e) : K) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro e he
    obtain ⟨he1,he2⟩ := mem_filter.mp he
    rw [sep _ (mem_image_of_mem word he1) he2]
  rw [eq]
  apply mul_ne_zero (nz a ha)
  apply Nat.cast_ne_zero.mpr
  exact (lt_of_lt_of_le (pos a ha) (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ha')).ne'

end HomWords
