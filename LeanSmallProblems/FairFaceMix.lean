module

public import LeanSmallProblems.FairFaceLevels

/-! Recombination on a low-dimensional face. The number of unrelated
people in the market does not enter the count of lost premiums. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable [Fintype I]

lemma Face.lock (c : Face u K H S F V v) (i : I) : ∃ q ∈ S, Lock u F (V i) q := by
  obtain ⟨q,h⟩ := positive_entry (c.tight i)
  have b : u q (V i q) = u q (F q) :=
    le_antisymm (le_of_not_gt fun t ↦ by rw [charge_high t] at h; exact lt_irrefl _ h)
      (c.rows.low i q)
  have a : q ∈ Active v := by rwa [charge_eq b] at h
  exact ⟨q,c.sub a,(c.rows.panels i).part,(c.rows.panels i).po,c.rows.low i,b,
    fun _ y g ↦ c.price.pin (c.tight i) (c.rows.low i) g y h⟩

variable [Finite G]

theorem Face.loss (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i)) (i : I)
    (b : Feasible Y) (g : Meets u F Y) :
    (Free Y).ncard ≤ (S ∩ (Strong u F (V i) \ Strong u F Y)).ncard :=
  (c.price.loss hu (c.tight i) (c.rows.low i) b g).trans
    (ncard_le_ncard (inter_subset_inter c.sub Subset.rfl))

theorem Face.both (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (y : Plan (V j) (V i) Q T D Y) (b : Disjoint D T)
    (z : ∀ l ∈ T, u l (F l) < u l (Q l)) :
    2 * (Free Y).ncard ≤ (S ∩ (Changes u F (V i) (V j) \ T)).ncard := by
  obtain ⟨q,_,x⟩ := c.lock i
  have a := pay_three x (c.rows.low j) y z
  have l := c.loss hu i y.1 a
  have r := c.loss hu j y.1 a
  rw [lost_eq y z] at l
  rw [lost_eq (reverse_plan y) z] at r
  have d : Disjoint (S ∩ Lost u F (V i) (V j) D)
      (S ∩ Lost u F (V j) (V i) (D ∪ T)ᶜ) :=
    disjoint_left.mpr fun _ p h ↦ h.2.1 (Or.inl p.2.1)
  have t := ncard_le_ncard (inter_subset_inter (Subset.rfl (s := S))
    (changes_sub (u := u) (X := V i) (W := V j) (F := F) b))
  rw [inter_union_distrib_left,ncard_union_eq d] at t
  omega

theorem Face.mix (c : Face u K H S F V v) (hu : ∀ i, StrictMono (u i))
    (e : Live u F) (y : Plan (V j) (V i) Q T D Y) (b : Disjoint D T)
    (m : J ⊆ D ∪ T) (z : ∀ l ∈ T, u l (F l) < u l (Q l)) :
    2 * ((Items (V i) J).ncard + Nat.card I + T.ncard + Credit (V j) (V i) J T D)
      ≤ 2 * (Nat.card G + J.ncard + (Items Q T).ncard) + (S \ T).ncard := by
  have := y.reserve (c.rows.panels j).part.1 (c.rows.panels i).part.1
    (Axis.positive e (c.rows.low j)) (Axis.positive e (c.rows.low i)) b m
  have h := (c.both hu y b z).trans (ncard_le_ncard
    (show S ∩ (Changes u F (V i) (V j) \ T) ⊆ S \ T from fun _ d ↦ ⟨d.1,d.2.2⟩))
  omega

end FairMany.Tariff
