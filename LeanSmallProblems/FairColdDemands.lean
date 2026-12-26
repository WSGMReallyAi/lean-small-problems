module

public import LeanSmallProblems.FairColdTriple

/-! Three different agents with genuinely preferred residual pairs.
The reference assignments may differ. All three pairs are disjoint
and above the same floor vector. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def Wanted (u : I → Set G → R) (F : I → Set G) (k : ℕ) (q : I) (A : Set G) :=
  ∃ i X, Large u F k i X ∧ Scale.Claim u X k q i A

lemma Wanted.size (w : Wanted u F k q A) : A.ncard = 2 := by
  obtain ⟨_,_,x,d⟩ := w
  have := d.count
  have := x.size
  omega

lemma Wanted.gain (w : Wanted u F k q A) : u q (F q) < u q A := by
  obtain ⟨_,_,x,d⟩ := w
  exact claim_pay x d

variable [Finite I] [Finite G]

lemma Wanted.free (w : Wanted u F k q A) (l : Cap u F 1)
    (b : Base u (fun _ ↦ k + 1) F) (g : ∀ j, Short u F j) :
    A ⊆ cold u F := by
  obtain ⟨_,_,x,d⟩ := w
  exact d.sub.trans (cold_large l b g x)

theorem spread (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (g : ∀ j, Short u F j) (hk : 5 ≤ k) (y : ∀ j, ∃ Y, Large u F k j Y)
    (m : Nat.card G + (hot u F).ncard + 1 < Nat.card I * 2 + 2 * k)
    (z : Nat.card G ≤ Nat.card I + 2 * k) :
    Packing.Spread (Wanted u F k) 2 := by
  refine ⟨fun _ _ w ↦ w.size.le,?_,?_⟩
  · intro i Z d
    obtain ⟨X,x⟩ := y i
    obtain ⟨q,A,w,a,f⟩ := next_pair x (A := Z) (by omega)
    have t := blocked l b.pos x w.sub (claim_pay x w).le (by omega)
    exact ⟨q,A,⟨i,X,x,w⟩,fun r ↦ t (r ▸ inside u F X i),f⟩
  intro i j h
  obtain ⟨Y,v⟩ := y i
  obtain ⟨X,x⟩ := y j
  obtain ⟨A,s,e,f⟩ := escape l b g x v m z h
  obtain ⟨q,a⟩ := Space.strict v.bad v.size s e
  have t := blocked l b.pos v s (claim_pay v a).le (by omega)
  exact ⟨q,A,⟨i,Y,v,a⟩,fun r ↦ t (r ▸ inside u F Y i),
    fun r ↦ f.not_ge (r.symm ▸ (claim_pay v a).le)⟩

variable [Nonempty I]

theorem triple (hu : ∀ j, StrictMono (u j)) (hk : 5 ≤ k)
    (b : Base u (fun _ ↦ k + 1) F) (l : Cap u F 1)
    (z : Nat.card G ≤ Nat.card I + 2 * k) (n : ¬ Solution u k) :
    Packing.Three (Wanted u F k) := by
  obtain ⟨g,_,y⟩ := everyone hu (by omega) b l z n
  obtain ⟨_,r⟩ := few hu (by omega) b l z n
  exact (spread b l g hk y (by omega) z).three (by omega)

end FairMany.Cold
