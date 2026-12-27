module

public import LeanSmallProblems.FairFeeOpt

/-! A closed class inside any active set, with simultaneous protection of the others. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

open Hot (ClosedMarket Market turn)
variable {C : I → I → Set G → Prop} [Finite I]

def Closed (u : I → Set G → R) (W : I → Set G) (C : I → I → Set G → Prop)
    (T S : Set I) :=
  ∀ j ∈ S, ∀ l ∈ T, ∀ A, C j l A → u l (W l) ≤ u l A → l ∈ S ∧ u l A ≤ u l (W l)

theorem sink_in (c : Market C W) (t : T.Nonempty)
    (a : ∀ Y, Feasible Y → (∀ j, ∃ l, C l j (Y j)) → Meets u W Y → Meets u Y W) :
    ∃ S ⊆ T, S.Nonempty ∧ Closed u W C T S := by
  classical
  let E (i j : I) := j ∈ T ∧ ∃ A, C i j A ∧ u j (W j) ≤ u j A
  obtain ⟨S,⟨f,s,d⟩,h⟩ := Set.Finite.exists_minimalFor id
    {S | S ⊆ T ∧ S.Nonempty ∧ ClosedMarket E S} (by toFinite_tac)
    ⟨T,Subset.rfl,t,fun _ _ _ v ↦ v.1⟩
  refine ⟨S,f,s,?_⟩
  intro i b q l A g z
  have v : E i q := ⟨l,A,g,z⟩
  obtain ⟨f,p,t,r⟩ := turn d b (fun _ e y c ↦ h ⟨e.trans f,y,c⟩ e) v
  have get (j) : ∃ B, C (f j) j B ∧ u j (W j) ≤ u j B ∧ (j = q → B = A) := by
    by_cases u : j = q
    · subst j; exact ⟨A,by rwa [t],z,fun _ ↦ rfl⟩
    rcases r _ u with e|⟨_,B,l,m⟩
    · exact ⟨W j,by rw [← e]; exact c.loop _,le_rfl,fun h ↦ (u h).elim⟩
    exact ⟨B,l,m,fun h ↦ (u h).elim⟩
  choose Y x m e using get
  have y : Feasible Y := by
    intro j l z b t
    by_contra h
    exact disjoint_left.mp (c.apart (p.ne h) h (x j) (x l)) b t
  exact ⟨d i b q v,by rw [← e q rfl]; exact a Y y (fun j ↦ ⟨_,x j⟩) m q⟩

end FairMany.Fee
