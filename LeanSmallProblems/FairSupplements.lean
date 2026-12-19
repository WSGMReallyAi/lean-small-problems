module

public import LeanSmallProblems.FairOverlap
import Mathlib.Combinatorics.Hall.Finite

/-! A second Hall test, on disjoint supplements. It can succeed even
when several agents rank the very same package uniquely first. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R L : Type*} [LinearOrder R] [Finite I] [Finite G] [Finite L]
  {u : I → Set G → R} {Z W : I → Set G} {P : Set G} {k d r : ℕ}

def Neighbors (E : I → L → Prop) (D : Set I) : Set L :=
  {x | ∃ i ∈ D, E i x}

lemma assign_neighbors {E : I → L → Prop} {D : Set I}
    (hall : ∀ A ⊆ D, A.ncard ≤ (Neighbors E A).ncard) :
    ∃ f : D → L, Injective f ∧ ∀ i : D, E i (f i) := by
  classical
  let := Fintype.ofFinite L
  let t (i : D) := ({x | E i x} : Set L).toFinset
  have ex : ∃ f : D → L, Injective f ∧ ∀ i, f i ∈ t i := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp
    intro s
    let A := Subtype.val '' (s : Set D)
    have eq : Neighbors E A = (s.biUnion t : Set L) := by
      ext x
      simp [Neighbors,A,t]
    have c := hall A (by rintro _ ⟨i,_,rfl⟩; exact i.property)
    unfold A at c
    rw [ncard_image_of_injective _ Subtype.val_injective,eq,ncard_coe_finset,ncard_coe_finset] at c
    exact c
  simpa [t] using ex

/-- The threshold can include both strict and weak comparisons. -/
def Protected (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) (i : I) (B : Set G) :=
  u i (Z i) ≤ u i B ∧ (i ∈ Big Z → u i (Z i) < u i B) ∧
    ∀ A ⊆ P, A.ncard = r → u i A ≤ u i B

omit [Finite G] in
/-- Start with any partial allocation, even an empty one. A supplement
may consist of several goods. Each must be available, and different
labels must represent disjoint sets. -/
theorem supplement_thresholds {T : I → Set (Set G)} {B : L → Set G}
    (hw : Feasible W) (avail : ∀ x, B x ⊆ Free W)
    (dis : Feasible B)
    (hall : ∀ A ⊆ {i | W i ∉ T i},
      A.ncard ≤ (Neighbors (fun i x ↦ W i ∪ B x ∈ T i) A).ncard) :
    ∃ X, Feasible X ∧ ∀ i, X i ∈ T i := by
  classical
  let D := {i | W i ∉ T i}
  obtain ⟨f,inj,h⟩ := assign_neighbors hall
  let extra i := if a : i ∈ D then B (f ⟨i,a⟩) else ∅
  have stock (i) : extra i ⊆ Free W := by
    unfold extra; split
    · exact avail _
    exact empty_subset _
  have safe : Feasible extra := by
    intro i l x a b
    unfold extra at a b
    split at a <;> split at b
    · exact congrArg Subtype.val (inj (dis a b))
    all_goals contradiction
  refine ⟨fun i ↦ W i ∪ extra i,?_,?_⟩
  · rintro i l x (a|a) (b|b)
    · exact hw a b
    · exact False.elim (stock l b i a)
    · exact False.elim (stock i a l b)
    exact safe a b
  intro i
  by_cases a : i ∈ D
  · simpa only [extra,dite_eq_left a] using (show W i ∪ B (f ⟨i,a⟩) ∈ T i from h ⟨i,a⟩)
  have g : W i ∈ T i := not_not.mp a
  simpa [extra,a] using g

def Pending (u : I → Set G → R) (Z W : I → Set G) (P : Set G) (r : ℕ) :=
  {i | ¬ Protected u Z P r i (W i)}

def Helps (u : I → Set G → R) (Z W : I → Set G) (P : Set G) (r : ℕ)
    (B : L → Set G) (i : I) (x : L) :=
  Protected u Z P r i (W i ∪ B x)

omit [Finite G] in
/-- Start with any partial allocation, even an empty one. A supplement
may consist of several goods. Each must be available, and different
labels must represent disjoint sets. -/
theorem supplement {B : L → Set G}
    (hw : Feasible W) (avail : ∀ x, B x ⊆ Free W)
    (dis : Feasible B)
    (hall : ∀ A ⊆ Pending u Z W P r,
      A.ncard ≤ (Neighbors (Helps u Z W P r B) A).ncard) :
    ∃ X, Feasible X ∧ ∀ i, Protected u Z P r i (X i) :=
  supplement_thresholds (T := fun i ↦ {A | Protected u Z P r i A}) hw avail dis hall

variable [Nonempty I]

/-- A negative instance forces a shortage of supplements in every
such menu, regardless of how partial packages are chosen. -/
theorem Limited.supplement_gap (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k)
    {B : L → Set G} (hw : Feasible W) (avail : ∀ x, B x ⊆ Free W) (dis : Feasible B) :
    ∃ A ⊆ Pending u Z W P r, (Neighbors (Helps u Z W P r B) A).ncard < A.ncard := by
  by_contra! hall
  obtain ⟨X,hx,v⟩ := supplement hw avail dis hall
  obtain ⟨i,_,T,t,c,g⟩ := hz.unprotected hu m dk hr three no sub enough hx
    (fun i ↦ (v i).1) (fun i ↦ (v i).2.1)
  exact g.not_ge ((v i).2.2 T t c)

/-- A free good that raises at least one member of A to the level of
every r-set in P. -/
def Boosters (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) (A : Set I) :=
  {x ∈ Free Z | ∃ i ∈ A, ∀ T ⊆ P, T.ncard = r → u i T ≤ u i (insert x (Z i))}

/-- An explicit Hall deficiency using just single free goods. -/
theorem Limited.booster_gap (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (sub : P ⊆ Free Z) (enough : (Free Z).ncard + d ≤ P.ncard + k) :
    ∃ A ⊆ Big Z ∪ Seekers u Z P r, (Boosters u Z P r A).ncard < A.ncard := by
  let B : Free Z → Set G := fun x ↦ {x.val}
  have dis : Feasible B := fun _ _ _ a b ↦ Subtype.ext
    ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp b))
  obtain ⟨A,a,g⟩ := hz.supplement_gap hu m dk hr three no sub enough hz.alloc
    (fun x ↦ singleton_subset_iff.mpr x.property) dis
  refine ⟨A,?_,?_⟩
  · intro i p
    by_cases b : i ∈ Big Z
    · exact .inl b
    right
    by_contra n
    exact a p ⟨le_rfl,fun f ↦ False.elim (b f),fun T t e ↦
      le_of_not_gt fun h ↦ n ⟨T,t,e,h⟩⟩
  have le : Boosters u Z P r A ⊆ Subtype.val '' Neighbors (Helps u Z Z P r B) A := by
    rintro x ⟨f,i,p,w⟩
    have gain := hu i (ssubset_insert (f i))
    refine ⟨⟨x,f⟩,⟨i,p,?_⟩,rfl⟩
    unfold Helps
    rw [show Z i ∪ B ⟨x,f⟩ = insert x (Z i) by ext; simp [B]]
    exact ⟨gain.le,fun _ ↦ gain,w⟩
  exact ((ncard_le_ncard le).trans ncard_image_le).trans_lt g

end FairMany.Growing
