module

public import LeanSmallProblems.FairFeeTree

/-! The inclusive individual charge theorem on a common floor. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype G]

lemma Opt.block (a : Opt u F p w ∅ W) (hu : ∀ j, StrictMono (u j))
    (x : Row u F X p w k i) (e : Meets (obj u F p) W X) : Blocked u W X k i := by
  by_contra n
  obtain ⟨Y,y,h,t,q,d⟩ := (jointly_single hu a.good x.part.1 n).replace
  have v (j) : obj u F p j (W j) ≤ obj u F p j (Y j) := by
    rcases t j with z|z|z
    · rw [z]
    · rw [z]; exact e j
    exact (rise e (x.cheap z) z.want).le
  have g : Desk u F p w ∅ Y := by
    refine ⟨y,above a.pay v,fun j b ↦ ?_⟩
    by_cases r : j = i
    · rw [r,h]; exact a.fit i (notMem_empty _)
    rcases t j with z|z|z
    · rw [z]; exact a.fit j b
    · rw [z]; exact x.normal j r
    exact (x.claim z).2
  exact (rise e (x.cheap d) d.want).not_ge (a.top Y g (fun j _ ↦ v j) _ (notMem_empty _))

variable [Fintype I] [Nonempty I]

theorem Rule.solve_pos (r : Rule u F p w k) (pos : ∀ j, 0 < p j) (hu : ∀ j, StrictMono (u j))
    (m : Nat.card G ≤ Nat.card I + 2 * k) : Solution u k := by
  by_contra n
  obtain ⟨W,a,_,f⟩ := r.opt hu n m
  obtain ⟨X,i,x,e,_⟩ := r.next hu n a.good a.pay
  obtain ⟨_,_,h,g,_⟩ := (a.block hu x e).saturated hu a.good x.part.1
    (r.ne a.pay) x.fail (by omega)
  have t : (Path W X i ∅ ∪ Cheapest p).Nonempty := ⟨i,Or.inr x.low⟩
  obtain ⟨S,d,s,c⟩ := a.sink (i := i) x.part.1 t
  exact c.no_tree a.toDesk x e pos g h (c.touch d s a.toDesk r pos hu n f h)

end FairMany.Fee
