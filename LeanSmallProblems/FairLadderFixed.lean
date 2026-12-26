module

public import LeanSmallProblems.FairLadderStep
public import Mathlib.Data.Fintype.Powerset

/-! Exact iteration of simultaneous increases. Representatives of tied
bundles are immaterial. All paths from a seed to a fixed point have the
same utility vector. The bound counts rounds, not work inside a round. -/
@[expose] public section
namespace FairMany.Ladder
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H L X Y : I → Set G} {E : Policy I G} {b : Stock I G} {i : I}
  {A : Set G} {t : ℕ}

lemma clear.down (c : clear u E H) (g : Meets u F H) : clear u E F := by
  obtain ⟨X,x,p,v,e⟩ := c
  exact ⟨X,x,p,fun i ↦ (g i).trans (v i),e⟩

lemma Lift.restrict (s : Lift u E b F i A) (g : Meets u F L) :
    Lift u E b L i A :=
  fun Y y p m d ↦ s Y y p (fun l ↦ (g l).trans (m l)) d

/-- Upper bounds need not be feasible utility vectors. -/
def Stop (u : I → Set G → R) (E : Policy I G) (b : Stock I G) (F : I → Set G) :=
  ∀ i A, Lift u E b F i A → u i A ≤ u i (F i)

structure Next (u : I → Set G → R) (E : Policy I G) (b : Stock I G)
    (F H : I → Set G) : Prop where
  step : Step u E b F H
  best : ∀ i A, Lift u E b F i A → u i A ≤ u i (H i)

lemma Next.fixed (a : Next u E b F H) (z : Meets u H F) (g : Meets u F H) :
    Next u E b F F :=
  ⟨a.step.weaken g,fun i A e ↦ (a.best i A e).trans (z i)⟩

lemma Next.monotone (a : Next u E b F H) (v : Next u E b L X) (g : Meets u F L) :
    Meets u H X := fun i ↦ v.best _ _ ((a.step i).restrict g)

lemma Step.bounded (s : Step u E b F H) (z : Stop u E b L) (g : Meets u F L) :
    Meets u H L := fun i ↦ z _ _ ((s i).restrict g)

/-- All strictly increasing synchronous iterations, including the empty path. -/
inductive Run (u : I → Set G → R) (E : Policy I G) (b : Stock I G) :
    (I → Set G) → (I → Set G) → ℕ → Prop where
  | nil (F : I → Set G) : Run u E b F F 0
  | cons {F H L : I → Set G} {t : ℕ} (a : Next u E b F H) (g : Meets u F H) (d : ¬ Meets u H F)
    (r : Run u E b H L t) : Run u E b F L (t + 1)

lemma Run.up (r : Run u E b F H t) : Meets u F H := by
  induction r with
  | nil => exact fun _ ↦ le_rfl
  | cons _ g _ _ ih => exact fun i ↦ (g i).trans (ih i)

lemma Run.least (r : Run u E b F H t) (z : Stop u E b L) (g : Meets u F L) :
    Meets u H L := by
  induction r with
  | nil => exact g
  | cons a _ _ _ ih => exact ih (a.step.bounded z g)

lemma Run.unique {s : ℕ} (r : Run u E b F H t) (r' : Run u E b F L s)
    (z : Next u E b H H) (z' : Next u E b L L) :
    ∀ i, u i (H i) = u i (L i) :=
  fun i ↦ le_antisymm (r.least z'.best r'.up i) (r'.least z.best r.up i)

/-- Each strictly increasing step removes at least one pair. -/
def above (u : I → Set G → R) (F : I → Set G) : Set (I × Set G) :=
  {p | u p.1 (F p.1) < u p.1 p.2}

lemma above_lt (g : Meets u F H) (z : ¬ Meets u H F) : above u H ⊂ above u F := by
  refine ⟨fun x e ↦ (g _).trans_lt e,?_⟩
  intro sub
  apply z
  intro i
  exact le_of_not_gt fun p ↦ (lt_irrefl (u i (H i))) (sub (a := (i,H i)) p)

variable [Finite G]

theorem Ready.next (a : Ready u E b F) : ∃ H, Next u E b F H ∧ Meets u F H := by
  have p i : ∃ A, Lift u E b F i A ∧ ∀ B, Lift u E b F i B → u i B ≤ u i A := by
    obtain ⟨A,h,v⟩ := Set.Finite.exists_maximalFor (u i) {A | Lift u E b F i A}
      (by toFinite_tac) ⟨F i,a.2 i⟩
    exact ⟨A,h,fun B t ↦ le_of_not_gt fun c ↦ c.not_ge (v t c.le)⟩
  choose H h v using p
  exact ⟨H,⟨h,v⟩,fun i ↦ v i _ (a.2 i)⟩

variable [Finite I]

lemma Run.length (r : Run u E b F H t) :
    t + (above u H).ncard ≤ (above u F).ncard := by
  induction r with
  | nil => simp
  | cons _ g d _ ih =>
    have := ncard_lt_ncard (above_lt g d)
    omega

lemma Run.count (r : Run u E b F H t) : t + Nat.card I ≤ Nat.card I * 2 ^ Nat.card G := by
  classical
  let w (i : I) : I × Set G := (i,F i)
  have d : Disjoint (above u F) (range w) := by
    rw [disjoint_left]
    rintro _ h ⟨i,rfl⟩
    exact lt_irrefl _ h
  have v := ncard_le_ncard (subset_univ (above u F ∪ range w))
  rw [ncard_union_eq d, ncard_range_of_injective (show Function.Injective w from
    fun _ _ z ↦ congrArg Prod.fst z),ncard_univ,Nat.card_prod] at v
  have card : Nat.card (Set G) = 2 ^ Nat.card G := by
    let := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  rw [card] at v
  have := r.length
  omega

variable [Nonempty I]

/-- Either a clear PO point is encountered or the simultaneous best
updates reach the least fixed point above the seed. -/
theorem Ready.converge (a : Ready u E b F) (hu : ∀ i, StrictMono (u i))
    (pos : positive E b) (n : ¬ clear u E F) :
    ∃ H t, Run u E b F H t ∧ attainable u H ∧ Next u E b H H := by
  suffices ∀ l, (above u F).ncard ≤ l →
      ∃ H t, Run u E b F H t ∧ attainable u H ∧ Next u E b H H from this _ le_rfl
  intro l
  induction l using Nat.strong_induction_on generalizing F with
  | ind l ih =>
    intro h
    obtain ⟨H,q,g⟩ := a.next
    by_cases z : Meets u H F
    · exact ⟨F,0,.nil _,a.1,q.fixed z g⟩
    have v := (q.step.advance hu pos a.1 g).resolve_left n
    have d := (ncard_lt_ncard (above_lt g z)).trans_le h
    obtain ⟨L,t,r,e,c⟩ := ih _ d v (fun w ↦ n (w.down g)) le_rfl
    exact ⟨L,t + 1,.cons q g z r,e,c⟩

end FairMany.Ladder
