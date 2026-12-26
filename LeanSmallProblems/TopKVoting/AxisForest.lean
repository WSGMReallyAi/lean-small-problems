module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Incidences between points and one line per coordinate direction

A coordinate slice can be crossed by at most one line. This proves the
forest edge bound directly, including isolated lines and arbitrary finite
sets of points along a line.
-/

@[expose] public section
open Finset
namespace TopKVoting.AxisForest

variable {A J Z : Type*} [DecidableEq A]

/-- Only point coordinates transverse to a line must be fixed. -/
def Compatible (loc : J → A → Z) (neigh : J → Finset A) : Prop :=
  ∀ i j a, a ∈ neigh i → a ∈ neigh j → ∀ b, b ≠ a → loc i b = loc j b

theorem incidences {loc : J → A → Z} {neigh : J → Finset A}
    (hinj : Function.Injective loc) (hs : Compatible loc neigh)
    (S : Finset J) (hne : S.Nonempty) :
    (∑ j ∈ S, #(neigh j)) + 1 ≤ #S + #(S.biUnion neigh) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : 1 < #S
    · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp ht
      have hx : ∃ a, loc i a ≠ loc j a := by
        by_contra! h
        exact hij (hinj (funext h))
      obtain ⟨a,ha⟩ := hx
      let p (x : J) := loc x a = loc i a
      let L := S.filter p
      let R := S.filter fun x => ¬p x
      have hi' : i ∈ L := mem_filter.mpr ⟨hi,rfl⟩
      have hj' : j ∈ R := mem_filter.mpr ⟨hj,Ne.symm ha⟩
      have hL : L ⊂ S := ⟨filter_subset _ _,fun he => ha (mem_filter.mp (he hj)).2.symm⟩
      have hR : R ⊂ S := ⟨filter_subset _ _,fun he => (mem_filter.mp (he hi)).2 rfl⟩
      have hu : L ∪ R = S := filter_union_filter_not_eq p S
      have hd : Disjoint L R := by
        exact disjoint_left.mpr fun _ hl hr => (mem_filter.mp hr).2 (mem_filter.mp hl).2
      have hc : #(L.biUnion neigh ∩ R.biUnion neigh) ≤ 1 := by
        have he : L.biUnion neigh ∩ R.biUnion neigh ⊆ {a} := by
          intro b hb
          obtain ⟨x,hx,hb'⟩ := mem_biUnion.mp (mem_inter.mp hb).1
          obtain ⟨y,hy,hb''⟩ := mem_biUnion.mp (mem_inter.mp hb).2
          apply mem_singleton.mpr
          by_contra h
          exact (mem_filter.mp hy).2 ((hs x y b hb' hb'' a (Ne.symm h)).symm.trans
            (mem_filter.mp hx).2)
        simpa using card_le_card he
      have hsum := ih L hL ⟨i,hi'⟩
      have hsum' := ih R hR ⟨j,hj'⟩
      have hcard := card_union_add_card_inter (L.biUnion neigh) (R.biUnion neigh)
      rw [← hu,card_union_of_disjoint hd,sum_union hd,union_biUnion]
      omega
    obtain ⟨i,hi⟩ := hne
    have he : S = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp (by omega : #S ≤ 1) _ hj _ hi),
        fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
    simp [he,add_comm]

def degree (S : Finset J) (neigh : J → Finset A) (a : A) : ℕ := #{j ∈ S | a ∈ neigh j}

lemma degree_sum (S : Finset J) (neigh : J → Finset A) :
    ∑ a ∈ S.biUnion neigh, degree S neigh a = ∑ j ∈ S, #(neigh j) := by
  rw [show (fun a => degree S neigh a) =
    (fun a => ∑ j ∈ S, if a ∈ neigh j then 1 else 0) by
      funext a
      simp [degree]]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have he : (S.biUnion neigh).filter (· ∈ neigh j) = neigh j := by
    ext a
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,h⟩,h⟩⟩
  rw [sum_boole,he,Nat.cast_id]

def excess (d : ℕ) := d - 2

/-- The total branching excess on both sides is at most the number of
lines touching just one point. There are no leaves on the point side. -/
theorem branching {loc : J → A → Z} {neigh : J → Finset A}
    (hinj : Function.Injective loc) (hs : Compatible loc neigh)
    (S : Finset J) (hmin : ∀ j ∈ S, 2 ≤ #(neigh j)) :
    (∑ a ∈ S.biUnion neigh, excess (degree S neigh a)) +
      ∑ j ∈ S, excess #(neigh j) ≤
    #{a ∈ S.biUnion neigh | degree S neigh a = 1} := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have hline (a : A) (ha : a ∈ S.biUnion neigh) :
      excess (degree S neigh a) + 2 =
      degree S neigh a + (if degree S neigh a = 1 then 1 else 0) := by
    obtain ⟨j,hj,hja⟩ := mem_biUnion.mp ha
    have hd : 0 < degree S neigh a := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hja⟩⟩
    unfold excess
    split <;> omega
  have hx := sum_congr (s₁ := S.biUnion neigh) rfl hline
  simp only [sum_add_distrib,degree_sum,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id] at hx
  have hp : ∑ j ∈ S, #(neigh j) = ∑ j ∈ S, (excess #(neigh j) + 2) :=
    sum_congr rfl fun j hj => (Nat.sub_add_cancel (hmin j hj)).symm
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at hp
  have he := incidences hinj hs S h
  omega

end TopKVoting.AxisForest
