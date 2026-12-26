module

public import LeanSmallProblems.FairOfferBound

/-! An unconditional two-row supply theorem. The only small-size
loss in using the same colour twice can be avoided when the two
target packages are disjoint. -/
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

def CanOffer (X W : I → Set G) (i j : I) (s t : ℕ) :=
  ∃ D, Stable X W i j D ∧ s ≤ (Offer X W i j D).ncard ∧ t ≤ (Offer W X j i D).ncard

lemma CanOffer.rev (h : CanOffer X W i j s t) : CanOffer W X j i t s := by
  obtain ⟨D,c,l,r⟩ := h
  exact ⟨D,c.symm,r,l⟩

variable [Finite I] [Finite G]

theorem shared (x : Partitioned X) (w : Partitioned W)
    (v : ∀ l, (W l).Nonempty) (e : ∀ l, (X l).Nonempty)
    (c : Stable X W i j D) (a : i ∈ D) (z : j ∈ D)
    (o : D.ncard ≤ (Links X W i j D).ncard + r)
    (m : Nat.card G + r + max s t ≤ Nat.card I + (X i).ncard + (W j).ncard) :
    CanOffer X W i j s t := by
  have := opening x w.1 v c z o (.inl a)
  rw [Links.rev] at o
  have := opening w x.1 e c.symm a o (.inl z)
  exact ⟨D,c,by omega,by omega⟩

theorem stock (x : Partitioned X) (w : Partitioned W)
    (v : ∀ l, (W l).Nonempty) (e : ∀ l, (X l).Nonempty)
    (m : Nat.card G + 2 + max s t ≤ Nat.card I + (X i).ncard + (W j).ncard) :
    CanOffer X W i j s t := by
  obtain ⟨f,h⟩ := group x.1 w.1 univ (Outside X W i j)
  change Linked X W i j f at h
  obtain ⟨c,d⟩ := both_fibre h x.1 w.1 (h.fibre i)
  exact shared x w v e c (.inl (fibre_self _ _)) (.inr (fibre_self _ _)) d m

theorem single (x : Partitioned X) (w : Partitioned W)
    (v : ∀ l, (W l).Nonempty) (e : ∀ l, (X l).Nonempty)
    (b : Disjoint (X i) (W j)) (o : 1 ≤ t)
    (m : Nat.card G + 1 + t ≤ Nat.card I + (X i).ncard + (W j).ncard) :
    CanOffer X W i j 1 t := by
  obtain ⟨f,h⟩ := group x.1 w.1 univ (Outside X W i j)
  change Linked X W i j f at h
  have c := h.stable (fibre_closed _ i) x.1 w.1
  have a := fibre_self f i
  have y := h.fibre i
  by_cases z : j ∈ Fibre f i
  · exact shared x w v e c a z y (by omega)
  by_cases d : (X i ∩ Items W (Fibre f i)).Nonempty
  · have l := ncard_le_ncard (from_side (X := X) (i := i) w.1 z)
    have := (ncard_pos (by toFinite_tac)).mpr d
    rw [Links.rev] at y
    have := opening w x.1 e c.symm a y (.inr b.symm)
    exact ⟨_,c,by omega,by omega⟩
  have p := links_count x w.1 v c z
  rw [not_nonempty_iff_eq_empty.mp d,ncard_empty] at p
  obtain ⟨u,g⟩ := both_fibre h x.1 w.1 p
  exact shared x w v e u (.inl a) (.inr (fibre_self _ _)) g (by omega)

theorem supply (x : Partitioned X) (w : Partitioned W)
    (v : ∀ l, (W l).Nonempty) (e : ∀ l, (X l).Nonempty)
    (a : 0 < s) (b : 0 < t)
    (m : Nat.card G + s + t ≤ Nat.card I + (X i).ncard + (W j).ncard) :
    CanOffer X W i j s t ∨
      ((s = 1 ∨ t = 1) ∧ (X i ∩ W j).Nonempty) := by
  by_cases d : s = 1 ∨ t = 1
  · by_cases l : (X i ∩ W j).Nonempty
    · exact Or.inr ⟨d,l⟩
    have c := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp l)
    rcases d with rfl|rfl
    · exact .inl (single x w v e c b m)
    exact .inl (single w x e v c.symm a (by omega)).rev
  exact .inl (stock x w v e (by omega))

end FairMany.Tariff
