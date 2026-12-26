module

public import LeanSmallProblems.FairPlateauMain

/-! At a lock, the strict coordinates form a tight demand on the
joint height-reserve diagram. Add the pinned agent and an additional
unit of strict improvement is impossible even with zero reserve. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Domain

def Strong (u : I → Set G → R) (F X : I → Set G) : Set I :=
  {j | u j (F j) < u j (X j)}

lemma keep_strong (x : Meets u F X) :
    Keeps u F X Y ↔ Meets u F Y ∧ Strong u F X ⊆ Strong u F Y :=
  keep_iff x

lemma Lock.off (p : Lock u F X q) : q ∉ Strong u F X :=
  fun v ↦ (show u q (F q) < u q (X q) from v).ne p.tie.symm

lemma Lock.exclude (p : Lock u F X q) :
    ¬ Can u F univ (insert q (Strong u F X)) ∅ 0 := by
  intro g
  obtain ⟨Y,y,m,t⟩ := all_can.mp g
  have k := (keep_strong p.base).mpr ⟨m,fun i e ↦ t i (.inr e)⟩
  exact (t q (mem_insert _ _)).not_ge (p.stop _ y k)

variable [Finite I] [Finite G]

theorem Lock.price (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (a : Can u F univ T ∅ r) :
    r < (insert q (Strong u F X) \ T).ncard := by
  by_contra! v
  have g := a.group hu (E := insert q (Strong u F X) \ T) (subset_univ _)
    (r := 0) (by simp) (by omega)
  exact p.exclude (g.mono (fun i h ↦ or_iff_not_imp_right.mpr fun n ↦ ⟨h,n⟩)
    Subset.rfl le_rfl)

theorem Lock.bound (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (a : Can u F univ T ∅ r) :
    r ≤ (Strong u F X \ T).ncard ∧
      (r = (Strong u F X \ T).ncard → q ∉ T) := by
  have c := p.price hu a
  by_cases e : q ∈ T
  · rw [show insert q (Strong u F X) \ T = Strong u F X \ T by
      ext; simp; grind] at c
    exact ⟨c.le,fun g ↦ (c.ne g).elim⟩
  rw [show insert q (Strong u F X) \ T = insert q (Strong u F X \ T) by
    ext; simp; grind,
    ncard_insert_of_notMem (show q ∉ Strong u F X \ T from fun h ↦ p.off h.1)] at c
  exact ⟨by omega,fun _ ↦ e⟩

theorem Lock.reserve (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (y : Feasible Y) (v : Meets u F Y) :
    (Free Y).ncard ≤ (Strong u F X \ Strong u F Y).ncard ∧
    ((Free Y).ncard = (Strong u F X \ Strong u F Y).ncard → u q (Y q) = u q (F q)) := by
  have a := p.bound hu (T := Strong u F Y) (r := (Free Y).ncard)
    (can_iff.mpr ⟨Y,all_pay.mpr ⟨y,v⟩,fun j h ↦ ⟨mem_univ _,h⟩,le_rfl⟩)
  exact ⟨a.1,fun t ↦ le_antisymm (le_of_not_gt (a.2 t)) (v q)⟩

theorem Lock.level (p : Lock u F X q) (hu : ∀ j, StrictMono (u j)) :
    Domain.L u F univ (Strong u F X) ∅ 0 ∧
    Height u F univ (insert q (Strong u F X)) ∅ 0 (Strong u F X).ncard := by
  have z := all_pay.mpr ⟨p.part.1,p.base⟩
  have e : gains u F (univ ∩ insert q (Strong u F X)) X = Strong u F X :=
    Subset.antisymm (fun _ h ↦ h.2) (fun _ h ↦ ⟨⟨mem_univ _,Or.inr h⟩,h⟩)
  refine ⟨⟨can_iff.mpr ⟨X,z,fun _ h ↦ ⟨mem_univ _,h⟩,Nat.zero_le _⟩,?_⟩,
    ⟨X,z,fun _ ↦ trivial,by rw [e],Nat.zero_le _⟩,?_⟩
  · intro r a
    simpa using (p.bound hu a).1
  rintro t ⟨Y,y,_,a,b⟩
  obtain ⟨v,h⟩ := all_pay.mp y
  have s : gains u F (univ ∩ insert q (Strong u F X)) Y ⊂ insert q (Strong u F X) := by
    refine ⟨fun _ w ↦ w.1.2,?_⟩
    exact fun r ↦ p.exclude (all_can.mpr ⟨Y,v,h,fun _ z ↦ (r z).2⟩)
  have := ncard_lt_ncard s
  rw [ncard_insert_of_notMem p.off] at this
  omega

theorem Lock.trade (p : Lock u F X q) (hu : ∀ j, StrictMono (u j))
    (g : Height u F univ (insert q (Strong u F X)) ∅ r t) :
    r + t ≤ (Strong u F X).ncard := by
  obtain ⟨Y,y,e,a⟩ := g.realize
  let T := gains u F (univ ∩ insert q (Strong u F X)) Y
  have s : T ⊆ insert q (Strong u F X) := fun _ w ↦ w.1.2
  have c := p.price hu (T := T) (r := r)
    (can_iff.mpr ⟨Y,y,fun _ w ↦ ⟨mem_univ _,w.2⟩,a⟩)
  have d := ncard_sdiff_add_ncard_of_subset s
  rw [ncard_insert_of_notMem p.off] at d
  change T.ncard = t at e
  omega

end FairMany.Plateau
