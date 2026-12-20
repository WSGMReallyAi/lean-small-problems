module

public import LeanSmallProblems.FairReserveTests
public import LeanSmallProblems.FairReserveFixed
public import LeanSmallProblems.FairReach

/-! A single demand per target and set of observers. -/
@[expose] public section
namespace FairMany.Deletion
open Set Reserve Growing

variable {I G R : Type*} [LinearOrder R]

abbrev Table (I : Type*) := I → Set I → ℕ

def Pass (u : I → Set G → R) (X : I → Set G) (j : I) (S : Set I) (l : ℕ) :=
  ∃ D ⊆ X j, D.ncard ≤ l ∧ ∀ i ∈ S, u i (X j \ D) ≤ u i (X i)

def Records (p : Table I) (u : I → Set G → R) (X : I → Set G) :=
  ∀ j S l, Pass u X j S l ↔ p j S ≤ l

structure Row (j : I) (f : Set I → ℕ) : Prop where
  own : f {j} = 0
  mono : Monotone f
  add : ∀ A B, f (A ∪ B) ≤ f A + f B

structure Valid (p : Table I) : Prop where
  rows : ∀ j, Row j (p j)
  sink : ∀ A : Set I, A.Nonempty → ∃ i ∈ A, ∀ j ∈ A, p j {i} = 0

variable {p q : Table I} {u : I → Set G → R} {X : I → Set G}

theorem record (m : ∀ i, StrictMono (u i)) (X : I → Set G) : ∃! p, Records p u X := by
  classical
  have ok (j : I) (S : Set I) : ∃ l, Pass u X j S l :=
    ⟨_,X j,Subset.rfl,le_rfl,fun i _ ↦ (m i).monotone (by simp)⟩
  have h : Records (fun j S ↦ Nat.find (ok j S)) u X := by
    intro j S l
    refine ⟨Nat.find_min' (ok j S),fun e ↦ ?_⟩
    obtain ⟨D,s,b,t⟩ := Nat.find_spec (ok j S)
    exact ⟨D,s,b.trans e,t⟩
  refine ⟨_,h,fun q r ↦ ?_⟩
  funext j S
  exact le_antisymm ((r j S _).mp ((h j S _).mpr le_rfl))
    ((h j S _).mp ((r j S _).mpr le_rfl))

theorem Records.tests (h : Records p u X) (T : Tests I) :
    examine T X (contours u X) ↔ ∀ j S l, T j S l → p j S ≤ l :=
  ⟨fun f j S l t ↦ (h j S l).mp (f j S l t),fun f j S l t ↦ (h j S l).mpr (f j S l t)⟩

def Attains (u : I → Set G → R) (p : Table I) :=
  ∃ X, Partitioned X ∧ Efficient u X ∧ Records p u X

theorem solves_iff (m : ∀ i, StrictMono (u i)) (T : Tests I) :
    Solves (examine T) u ↔ ∃ p, Attains u p ∧ ∀ j S l, T j S l → p j S ≤ l := by
  constructor
  · rintro ⟨X,x,y,t⟩
    obtain ⟨p,r,_⟩ := record m X
    exact ⟨p,⟨X,x,y,r⟩,(r.tests T).mp t⟩
  rintro ⟨p,⟨X,x,y,r⟩,t⟩
  exact ⟨X,x,y,(r.tests T).mpr t⟩

lemma sink_exists [Finite I] (x : Feasible X) (po : Efficient u X) (A : Set I)
    (a : A.Nonempty) : ∃ i ∈ A, ∀ j ∈ A, u i (X j) ≤ u i (X i) := by
  obtain ⟨p,hp,small⟩ := Set.Finite.exists_minimalFor (Reach u X X) A (toFinite _) a
  refine ⟨p,hp,fun l hl ↦ ?_⟩
  by_contra! gain
  have edge := closed_reach u X X p p (root_mem _ _ _ _) l gain.le
  have back : p ∈ Reach u X X l := small hl (nested edge) (root_mem _ _ _ _)
  obtain ⟨f,hf,he,hw⟩ := move back
  have val (i) : u i (X i) ≤ u i (X (f i)) := by
    by_cases hi : i = p
    · rw [hi,he]; exact gain.le
    exact (hw i hi).elim (fun e ↦ by rw [← e]) id
  have t := po (X ∘ f) (fun _ _ _ b c ↦ hf (x b c)) val p
  exact gain.not_ge (by simpa [he] using t)

lemma Records.zero (r : Records p u X) (i j : I) (e : u i (X j) ≤ u i (X i)) :
    p j {i} = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (r j {i} _).mp ⟨∅,empty_subset _,by simp,by simpa using e⟩

theorem Records.valid [Finite I] [Finite G] (r : Records p u X) (m : ∀ i, StrictMono (u i))
    (x : Feasible X) (po : Efficient u X) : Valid p := by
  constructor
  · intro j
    refine ⟨r.zero j j le_rfl,fun A B s ↦ ?_,fun A B ↦ ?_⟩
    · obtain ⟨D,d,b,t⟩ := (r j B _).mpr le_rfl
      exact (r j A _).mp ⟨D,d,b,fun i e ↦ t i (s e)⟩
    obtain ⟨D,d,b,t⟩ := (r j A _).mpr le_rfl
    obtain ⟨E,e,c,w⟩ := (r j B _).mpr le_rfl
    refine (r j _ _).mp ⟨D ∪ E,union_subset d e,(ncard_union_le _ _).trans
      (Nat.add_le_add b c),?_⟩
    rintro i (h|h)
    · exact ((m i).monotone (sdiff_subset_sdiff_right subset_union_left)).trans (t i h)
    exact ((m i).monotone (sdiff_subset_sdiff_right subset_union_right)).trans (w i h)
  intro A a
  obtain ⟨i,b,c⟩ := sink_exists x po A a
  exact ⟨i,b,fun j h ↦ r.zero i j (c j h)⟩

end FairMany.Deletion
