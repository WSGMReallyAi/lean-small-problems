module

public import LeanSmallProblems.FairLeafOne

/-! The price-sum boundary, including zero prices and all simultaneous payments. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable {p : I → ℕ}
open Ceiling

variable [Fintype I] [Finite G] [Nonempty I]

/-- A partial profile with conditional ceilings and joint lower costs.
The endpoint is included throughout the twice-budget region. -/
theorem Paid.solve (c : Paid u F p) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (a : attainable u F) (e : ∀ j, u j ∅ < u j (F j))
    (b : ∀ j, Enough u F j (k + 1))
    (m : Nat.card G ≤ Nat.card I + k + ∑ j, p j)
    (l : Nat.card G = Nat.card I + k + ∑ j, p j → ∑ j, p j ≤ k) :
    Solution u k := by
  by_contra n
  obtain ⟨X,i,x,_,v,f,s,o⟩ := c.plane hu b a (fun _ ↦ le_rfl) (fun _ _ ↦ rfl) n
  have t := l (m.antisymm o)
  have ne {Y : I → Set G} (y : Feasible Y) (g : Meets u F Y) (j) : (Y j).Nonempty :=
    (ncard_pos (by toFinite_tac)).mp ((Nat.zero_le _).trans_lt (c Y y g j))
  by_cases z : 0 < p i
  · obtain ⟨W,w,g,d⟩ := avoid_bursts (p := p) (S := Cheapest p) hu a e
      (fun j _ ↦ z.trans_le (s j)) (fun j _ ↦ b j) t (fun _ _ ↦ by omega)
    obtain ⟨Y,r,j,p'⟩ := c.above hu b n m w g
    exact d Y r j p'
  have d : Board u F p {i} X := ⟨x.1,v,(c.burst hu (b _) x.1 v f s m).fit⟩
  obtain ⟨W,w⟩ := d.best (Cheapest p)
  obtain ⟨Y,g,j,r⟩ := c.above hu b n m w.good w.base
  obtain ⟨Z,y⟩ := w.restore hu r (ne w.good w.base) t (by omega) (b i) (fun j r ↦ g j r.1)
  have low (j) (r : j ∈ Cheapest p) : p j = 0 := by have := r i; omega
  apply c.ones hu h e b n m low y.good y.base
  intro j v
  have := low j (notMem_compl_iff.mp v)
  have := y.size j (notMem_empty _)
  have := c Z y.good y.base j
  omega

end FairMany.Retain
