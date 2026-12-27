module

public import LeanSmallProblems.FairLeafPriority

/-! A minimum-price failure for every simultaneous increase on the cheapest group. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G] [Nonempty I]

omit [Finite G] [Fintype I] in
lemma cheapest_nonempty [Finite I] (p : I → ℕ) : (Cheapest p).Nonempty := by
  obtain ⟨q,_,h⟩ := Set.Finite.exists_minimalFor p univ (by toFinite_tac) univ_nonempty
  exact ⟨q,fun j ↦ le_of_not_gt fun z ↦ z.not_ge (h (j := j) (mem_univ _) z.le)⟩

theorem Paid.plane (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : ∀ j, Enough u F j (k + 1)) (a : attainable u H) (l : Meets u F H)
    (v : ∀ j ∉ Cheapest p, H j = F j) (n : ¬ Solution u k) :
    ∃ X i, Partitioned X ∧ Meets u H X ∧ Meets u F X ∧ Fails u X k (X i) ∧
      i ∈ Cheapest p ∧ Nat.card I + k + ∑ j, p j ≤ Nat.card G := by
  have o (j) (h : j ∉ Cheapest p) : 0 < p j :=
    lt_of_not_ge fun r ↦ h fun _ ↦ r.trans (Nat.zero_le _)
  obtain ⟨X,x⟩ := Front.panel hu a (Cheapest p)
  have m : Meets u F X := fun j ↦ (l j).trans (x.base j)
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun e ↦ n ⟨X,x.part,x.po,e⟩)
  have s := c.inside hu b x (cheapest_nonempty p) o l v f
  obtain ⟨q,A,h⟩ := some_claim hu f
  refine ⟨X,i,x.part,x.base,m,f,s,excess (j := i) x.part.1 (c X x.part.1 m) ?_⟩
  have := s q
  have := h.count
  have := c.claim hu (b i) x.part.1 m h
  omega

theorem Paid.above (c : Paid u F p) (hu : ∀ j, StrictMono (u j))
    (b : ∀ j, Enough u F j (k + 1)) (n : ¬ Solution u k)
    (m : Nat.card G ≤ Nat.card I + k + ∑ j, p j)
    (w : Feasible W) (v : Meets u F W) :
    ∃ X, (∀ j ∈ Cheapest p, u j (W j) ≤ u j (X j)) ∧
      ∃ i, Burst u F p (Cheapest p) X k i := by
  classical
  let H j := if j ∈ Cheapest p then W j else F j
  have t : Meets u F H := by
    intro j
    by_cases h : j ∈ Cheapest p
    · simpa [H,h] using v j
    simp [H,h]
  have l : Meets u H W := by
    intro j
    by_cases h : j ∈ Cheapest p
    · simp [H,h]
    simpa [H,h] using v j
  obtain ⟨X,i,x,g,h,f,s,_⟩ := c.plane hu b ⟨W,w,l⟩ t (fun j d ↦ by simp [H,d]) n
  exact ⟨X,fun j d ↦ by simpa [H,d] using g j,i,c.burst hu (b _) x.1 h f s m⟩

end FairMany.Retain
