module

public import LeanSmallProblems.FairFeeProbe

/-! Any claimed package leaves room for the exceptional agent after the transfer. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}

variable [Fintype I] [Fintype G]

theorem Blank.fill (y : Blank u F W X Y bill tax {q}) (x : Row u F X bill tax k i)
    (r : Rule u F bill tax k) (hu : ∀ j, StrictMono (u j))
    (a : Nat.card G + ∑ z, tax z = Nat.card I + ∑ j, bill j + k) (p : A ⊆ Free Y)
    (g : Scale.Claim u X k l i A) (n : ¬ ∃ Z, Desk u F bill tax ∅ Z) :
    l ≠ q ∧ ∃ Z, Desk u F bill tax {q} Z ∧ Z l = A ∧
      ∀ j, j ≠ l → j ≠ q → Z j = Y j := by
  obtain ⟨V,v,t,o,_⟩ := Ceiling.put y.good (i := l) (p.trans subset_union_right)
  have d (j) (s : j ≠ q) : Rate tax (bill j) (V j) := by
    by_cases h : j = l
    · subst j; rw [t]; exact (x.claim g).2
    rw [o j h]; exact y.fit j s
  have e (j) (s : j ≠ q) : u j (F j) ≤ u j (V j) := by
    by_cases h : j = l
    · subst j; rw [t]; exact (x.pay _).trans g.want.le
    rw [o j h]; exact y.pay j s
  have z : l ≠ q := by
    intro h
    apply n
    refine ⟨V,v,fun j ↦ ?_,fun j _ ↦ ?_⟩
    · by_cases b : j = q
      · rw [b,← h,t]; exact (x.pay _).trans g.want.le
      exact e _ b
    by_cases b : j = q
    · rw [b,← h,t]; exact (x.claim g).2
    exact d _ b
  have s : (Free Y \ A) ∪ Y l ⊆ Free V := by
    intro w c j j'
    by_cases h : j = l
    · rw [h,t] at j'
      exact c.elim (fun a ↦ a.2 j') (fun b ↦ p j' _ b)
    rw [o j h] at j'
    exact c.elim (fun a ↦ a.1 _ j') (fun b ↦ h (y.good j' b))
  have card : k + 1 ≤ (Free V).ncard := by
    refine le_trans ?_ (ncard_le_ncard s)
    have u' : Disjoint (Free Y \ A) (Y l) := disjoint_left.mpr fun _ f ↦ f.1 l
    rw [ncard_union_eq u']
    have := y.stock a
    have := (x.claim g).1
    have := x.low q
    have := ncard_sdiff_add_ncard_of_subset p
    have h : (Y l).Nonempty := by
      by_contra! h
      have := y.pay l z
      rw [h] at this
      exact (r.base.pos l).not_ge this
    have := (ncard_pos (by toFinite_tac)).mpr h
    omega
  obtain ⟨Z,w,h,g'⟩ := add_stock v (Subset.refl (Free V)) q
  have pay (j) (s : j ≠ q) : u j (F j) ≤ u j (Z j) := by rw [g' j s]; exact e _ s
  refine ⟨z,Z,⟨w,fun j ↦ ?_,fun j b ↦ by rw [g' j b]; exact d j b⟩,
    (g' l z).trans t,fun j m h ↦ (g' j h).trans (o j m)⟩
  by_cases b : j = q
  · subst j
    apply (r.base.cap q).le hu ⟨Z,w,Subset.rfl,pay⟩
    rw [h]; exact card.trans (ncard_le_ncard subset_union_right)
  exact pay j b

end FairMany.Fee
