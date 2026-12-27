module

public import LeanSmallProblems.FairHotTree

/-! The inclusive full-population threshold for marked payments. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

lemma Opt.block (w : Opt u F U b ∅ W) (hu : ∀ j, StrictMono (u j))
    (x : Row u F X U k b i) (e : Meets u W X) : Blocked u W X k i := by
  by_contra n
  obtain ⟨Y,y,h,t,q,d⟩ := (jointly_single hu w.good x.part.1 n).replace
  have v (j) : u j (W j) ≤ u j (Y j) := by
    rcases t j with z|z|z
    · rw [z]
    · rw [z]; exact e j
    exact (e j).trans z.want.le
  have g : Desk u F U b ∅ Y := by
    refine ⟨y,fun j ↦ (w.pay j).trans (v j),fun j p ↦ ?_⟩
    by_cases r : j = i
    · rw [r,h]; exact w.fit i (notMem_empty _)
    rcases t j with z|z|z
    · rw [z]; exact w.fit j p
    · rw [z]; exact x.normal j r
    exact (x.claim z).unit
  exact ((e q).trans_lt d.want).not_ge (w.top Y g (fun j _ ↦ v j) _ (notMem_empty _))

variable [Finite I] [Finite G] [Nonempty I]

theorem Rule.solve (r : Rule u F U k b) (hu : ∀ j, StrictMono (u j))
    (m : Nat.card G ≤ Nat.card I + 2 * k) : Solution u k := by
  by_contra n
  obtain ⟨W,w,_,f⟩ := r.opt hu n m
  obtain ⟨X,i,x,e,_⟩ := r.next hu n w.good w.pay
  obtain ⟨_,_,h,g,_⟩ := (w.block hu x e).saturated hu w.good x.part.1
    (r.ne w.pay) x.fail (by omega)
  obtain ⟨S,s,c⟩ := w.sink (trade_market (i := i) w.good x.part.1)
    (fun _ _ _ a ↦ w.trade x a)
  obtain ⟨j,d,p⟩ := c.ordinary s (fun _ _ ↦ Or.inl rfl) w.toDesk r hu n f
  exact c.no_tree w.toDesk x e r.mark g h d p

end FairMany.Hot
