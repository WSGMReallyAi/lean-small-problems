module

public import LeanSmallProblems.FairHotMarket

/-! One fixed nonempty closed class simultaneously rules out all strict offers. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable {C : I → I → Set G → Prop} [Finite I] [Nonempty I]

theorem Market.sink (c : Market C W)
    (a : ∀ Y, Feasible Y → (∀ j, ∃ l, C l j (Y j)) → Meets u W Y → Meets u Y W) :
    ∃ S, S.Nonempty ∧ Sink u W C S := by
  classical
  let E (i j : I) := ∃ A, C i j A ∧ u j (W j) ≤ u j A
  obtain ⟨S,⟨s,d⟩,h⟩ := Set.Finite.exists_minimalFor id
    {S | S.Nonempty ∧ ClosedMarket E S} (by toFinite_tac)
    ⟨univ,univ_nonempty,fun _ _ _ _ ↦ mem_univ _⟩
  refine ⟨S,s,?_⟩
  intro i b q A g z
  have v : E i q := ⟨A,g,z⟩
  obtain ⟨f,p,t,r⟩ := turn d b (fun _ e y c ↦ h ⟨y,c⟩ e) v
  have get (j) : ∃ B, C (f j) j B ∧ u j (W j) ≤ u j B ∧ (j = q → B = A) := by
    by_cases u : j = q
    · subst j; exact ⟨A,by rwa [t],z,fun _ ↦ rfl⟩
    rcases r _ u with e|⟨B,l,m⟩
    · exact ⟨W j,by rw [← e]; exact c.loop _,le_rfl,fun h ↦ (u h).elim⟩
    exact ⟨B,l,m,fun h ↦ (u h).elim⟩
  choose Y x m e using get
  have y : Feasible Y := by
    intro j l z b t
    by_contra h
    exact disjoint_left.mp (c.apart (p.ne h) h (x j) (x l)) b t
  exact ⟨d i b q v,by rw [← e q rfl]; exact a Y y (fun j ↦ ⟨_,x j⟩) m q⟩

theorem Opt.sink (w : Opt u F U b ∅ W) (c : Market C W)
    (t : ∀ j l A, C j l A → Unit b U A) : ∃ S, S.Nonempty ∧ Sink u W C S := by
  apply c.sink
  intro Y y g m j
  have z : Desk u F U b ∅ Y := by
    refine ⟨y,fun i ↦ (w.pay i).trans (m i),fun l _ ↦ ?_⟩
    obtain ⟨p,a⟩ := g l
    exact t _ _ _ a
  exact w.top Y z (fun l _ ↦ m l) j (notMem_empty _)

end FairMany.Hot
