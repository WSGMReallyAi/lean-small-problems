module

public import LeanSmallProblems.FairFeeFill

/-! All individual rates attainable at a priority maximum with no unused marks. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable {bill : I → ℕ} {tax : G → ℕ}

variable [Fintype I] [Fintype G] [Nonempty I]

theorem Rule.complete (r : Rule u F bill tax k) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ Z, Desk u F bill tax ∅ Z := by
  by_contra d
  obtain ⟨Z,z,e⟩ := r.base.att
  obtain ⟨V,q,t,_,_⟩ := r.next hu n z e
  have w' : Desk u F bill tax {q} V := ⟨t.part.1,t.pay,t.normal⟩
  obtain ⟨W,w⟩ := w'.opt
  obtain ⟨X,i,x,g,s⟩ := r.next hu n w.good w.pay
  obtain ⟨Y,y,l,A,f,h⟩ := w.toDesk.probe x r s m d
  obtain ⟨a,L,v,l',o⟩ := y.fill x r hu s f h d
  have b' : obj u F bill l (W l) < obj u F bill l (L l) := by
    rw [l']; exact rise g (x.cheap h) h.want
  refine b'.not_ge (w.top L v ?_ l a)
  intro j u'
  by_cases e' : j = l
  · subst j; exact b'.le
  rw [o j e' u']
  exact y.stay g u'

theorem Rule.opt (r : Rule u F bill tax k) (hu : ∀ j, StrictMono (u j))
    (n : ¬ Solution u k) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ W, Opt u F bill tax ∅ W ∧ Disjoint (Free W) (marked tax) ∧ (Free W).ncard = k := by
  obtain ⟨Z,z⟩ := r.complete hu n m
  obtain ⟨W,w⟩ := z.opt
  obtain ⟨X,i,x,g,s⟩ := r.next hu n w.good w.pay
  obtain ⟨Y,y,_⟩ := splice x w.good w.pay (notMem_empty i)
    (fun j _ ↦ w.fit _ (notMem_empty j)) (fun _ h ↦ False.elim h)
  refine ⟨Y,w.raise y.finish (fun _ ↦ y.stay g (notMem_empty _)),y.keep,?_⟩
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ ↦ (y.fit j (notMem_empty _)).eq)
  have := total tax y.good
  rw [plain y.keep,sum,norm,s] at this
  omega

end FairMany.Fee
