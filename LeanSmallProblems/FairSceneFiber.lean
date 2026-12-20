module

public import LeanSmallProblems.FairSceneJoint

/-! Exact classification of table families at one Pareto utility vector. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I G T : Type} {u : I → Set G → ℕ} {X Y : I → Set G}
  {p : T → Table I}

def Same (u : I → Set G → ℕ) (X Y : I → Set G) :=
  ∀ i, u i (Y i) = u i (X i)

def Fiber (u : I → Set G → ℕ) (X : I → Set G) : Set (Table I) :=
  {q | ∃ Y, Feasible Y ∧ Same u X Y ∧ Records q u Y}

lemma Same.efficient (h : Same u X Y) (e : Efficient u X) : Efficient u Y := by
  intro Z z a i
  rw [h i]
  exact e Z z (fun j ↦ (h j).ge.trans (a j)) i

structure Market (u : I → Set G → ℕ) (X : I → Set G) : Prop where
  strict : ∀ i, StrictMono (u i)
  zero : ∀ i, u i ∅ = 0
  dr : ∀ i, FairDivision.DR (u i)
  full : Partitioned X
  po : Efficient u X

def AtPoint (P : Set (Table I)) :=
  ∃ G : Type, Finite G ∧ ∃ (u : I → Set G → ℕ) (X : I → Set G), Market u X ∧ Fiber u X = P

lemma Market.finite [Finite I] [Finite G] (h : Market u X) : (Fiber u X).Finite := by
  choose f hf _ using fun Y ↦ record h.strict Y
  apply (finite_range f).subset
  rintro q ⟨Y,_,_,r⟩
  exact ⟨Y,(record h.strict Y).unique (hf Y) r⟩

lemma Market.nonempty (h : Market u X) : (Fiber u X).Nonempty := by
  obtain ⟨q,r,_⟩ := record h.strict X
  exact ⟨q,X,h.full.1,fun _ ↦ rfl,r⟩

lemma Market.valid [Finite I] [Finite G] (h : Market u X)
    {q} (a : q ∈ Fiber u X) : Valid q := by
  obtain ⟨Y,y,d,r⟩ := a
  exact r.valid h.strict y (d.efficient h.po)

theorem atPoint_iff [Finite I] [Nontrivial I] (P : Set (Table I)) :
    AtPoint P ↔ P.Nonempty ∧ P.Finite ∧ ∀ q ∈ P, Valid q := by
  classical
  constructor
  · rintro ⟨G,g,u,X,h,rfl⟩
    exact ⟨h.nonempty,h.finite,fun _ ↦ h.valid⟩
  rintro ⟨⟨q,a⟩,k,v⟩
  have : Finite P := k
  let t : P := ⟨q,a⟩
  obtain ⟨G,g,X,u,h⟩ := finite_menu (fun l : P ↦ v l l.property) (fun _ _ ↦ 0)
  have po := (h.efficient_iff t).mpr (fun _ _ _ ↦ le_rfl)
  refine ⟨G,g,u,X t,⟨h.strict,h.zero,h.dr,h.full t,po⟩,?_⟩
  ext r
  change (∃ Y, Feasible Y ∧ (∀ i, u i (Y i) = u i (X t i)) ∧ Records r u Y) ↔ _
  rw [h.fiber]
  exact ⟨fun ⟨s,_,e⟩ ↦ e.symm ▸ s.property,fun a ↦ ⟨⟨r,a⟩,rfl,rfl⟩⟩

theorem Market.solve [Finite I] [Finite G] (h : Market u X) (F : Reserve.Tests I) :
    (∃ Y, Partitioned Y ∧ Efficient u Y ∧ (∀ i, u i (X i) ≤ u i (Y i)) ∧
        Reserve.examine F Y (contours u Y)) ↔
      ∃ q ∈ Fiber u X, ∀ j S l, F j S l → q j S ≤ l := by
  classical
  constructor
  · rintro ⟨Y,y,_,a,d⟩
    obtain ⟨q,r,_⟩ := record h.strict Y
    exact ⟨q,⟨Y,y.1,fun i ↦ le_antisymm (h.po Y y.1 a i) (a i),r⟩,(r.tests F).mp d⟩
  rintro ⟨q,⟨Y,y,e,r⟩,d⟩
  have po := e.efficient h.po
  refine ⟨Y,⟨y,?_⟩,po,fun i ↦ (e i).ge,(r.tests F).mpr d⟩
  intro x
  obtain ⟨i,_⟩ := h.full.2 x
  by_contra! no
  let Z j := if j = i then insert x (Y j) else Y j
  have z : Feasible Z := by
    intro a b g l m
    unfold Z at l m
    split at l <;> split at m <;> subst_vars <;> grind [Feasible]
  have more := po Z z (fun j ↦ (h.strict j).monotone (by unfold Z; split <;> simp)) i
  exact (h.strict i (show Y i ⊂ Z i by
    simp [Z,ssubset_insert (no i)])).not_ge more

end FairMany.Deletion
