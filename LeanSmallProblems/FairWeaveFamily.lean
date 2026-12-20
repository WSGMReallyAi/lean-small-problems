module

public import LeanSmallProblems.FairWeaveStock
import Mathlib.Tactic.Linarith

/-! At the odd boundary all pivot outcomes are distinct. A diagonal
mistake can only persist when the improving packets from different
points intersect. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint Deletion
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t r : ℕ}

def solved (u : I → Set G → R) (k : ℕ) :=
  ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y

theorem pair [Nonempty I] (m : ∀ i, StrictMono (u i))
    (size : Nat.card G = Nat.card I + k + d) (pos : 0 < r)
    (rt : r ≤ t) (pay : d + 1 ≤ t + r) {i j : I} (ne : i ≠ j)
    {A B : Set G} (a : high u i A t) (b : high u j B t) (dis : Disjoint A B)
    (cost : A.ncard + B.ncard + (Nat.card I - 3) * r ≤ k) :
    solved u k := by
  classical
  let F l := if l = i then A else if l = j then B else ∅
  have fi : F i = A := by simp [F]
  have fj : F j = B := by simp [F,ne.symm]
  have sep : Feasible F := by
    have h := disjoint_left.mp dis
    intro x y g e f
    unfold F at e f
    split_ifs at e f <;> grind
  have big : A.Nonempty := (ncard_pos (toFinite _)).mp
    (by_contradiction fun h ↦ (a A (by omega)).false)
  have large : B.Nonempty := (ncard_pos (toFinite _)).mp
    (by_contradiction fun h ↦ (b B (by omega)).false)
  have l : live F = {i,j} := by
    ext x; by_cases p : x = i
    · subst x; simp [live,fi,big]
    by_cases q : x = j
    · subst x; simp [live,fj,large]
    simp [live,F,p,q]
  have f : used F = A.ncard + B.ncard := by
    have eq : (⋃ x, F x) = A ∪ B := by
      ext g
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨x,z⟩
        unfold F at z; split_ifs at z <;> grind
      rintro (p|p)
      · exact ⟨i,by rwa [fi]⟩
      exact ⟨j,by rwa [fj]⟩
    rw [used,eq,ncard_union_eq dis]
  have h (x) (p : x ∈ live F) : high u x (F x) t := by
    rw [l,mem_insert_iff,mem_singleton_iff] at p
    rcases p with rfl|rfl
    · rwa [fi]
    rwa [fj]
  obtain ⟨Y,y,e,w,_⟩ := weave m sep h size pos rt
    (by rw [f,l,ncard_pair ne,Nat.sub_sub]; exact cost)
    (by rw [l,ncard_pair ne]; simpa using pay)
  exact ⟨Y,y,e,w⟩

structure Point (u : I → Set G → R) (k t : ℕ) (a : I)
    (Y : I → Set G) (j : I) (A : Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  full : live Y = univ
  bad : ¬ Pass u Y j univ k
  ne : a ≠ j
  own : (Y a).ncard = t
  top : ∀ B : Set G, B.ncard ≤ t → u a B ≤ u a (Y a)
  large : (Y j).ncard = k + t + 1
  small : ∀ i, i ≠ a → i ≠ j → (Y i).ncard = 1
  inside : A ⊆ Y j
  amount : A.ncard = t + 1
  only : sole u Y univ a A

theorem family (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I) (ht : 2 ≤ t)
    (size : Nat.card G = Nat.card I + k + (2 * t - 1))
    (cost : (Nat.card I - 2) * (2 * t - 1) + t ≤ k) :
    solved u k ∨ ∃ (Y : I → I → Set G) (j : I → I) (A : I → Set G),
      ∀ a, Point u k t a (Y a) (j a) (A a) := by
  classical
  by_cases no : solved u k
  · exact .inl no
  right
  have make (a : I) : ∃ Y j A, Point u k t a Y j A := by
    obtain ⟨Y,y,p,l,w⟩ := frontier_interval m n size (by omega) ht cost a
    have fail : ∃ j, ¬ Pass u Y j univ k := by
      by_contra! all
      apply no
      refine ⟨Y,y,p,fun j ↦ ?_⟩
      obtain ⟨D,x,b,h⟩ := all j
      exact ⟨D,x,b,fun i ↦ h i trivial⟩
    obtain ⟨j,b⟩ := fail
    obtain ⟨⟨A,f,c,big,v,ne,o,h⟩,_,_⟩ := w j b
    have t' := pair_size y.1 l (q := k + (2 * t - 1)) (by omega) ne
    refine ⟨Y,j,A,y,p,l,b,ne,by omega,h,by omega,?_,f,by omega,o⟩
    intro i ia ij
    have z := triple_size y.1 l (q := k + (2 * t - 1)) (by omega) ia ij ne
    have pos := (ncard_pos (toFinite _)).mpr (show (Y i).Nonempty from
      show i ∈ live Y by rw [l]; trivial)
    omega
  choose Y j A ok using make
  exact ⟨Y,j,A,ok⟩

variable {Y : I → I → Set G} {j : I → I} {A : I → Set G}

omit [Finite I] [Finite G] in
theorem distinct (ht : 2 ≤ t) (p : ∀ a, Point u k t a (Y a) (j a) (A a)) :
    Function.Injective Y := by
  intro i l e
  by_contra n
  have v := (p i).own
  rw [e] at v
  by_cases eq : i = j l
  · rw [eq,(p l).large] at v; omega
  rw [(p l).small i n eq] at v; omega

omit [Finite I] in
theorem reverse (m : ∀ i, StrictMono (u i)) (ht : 2 ≤ t) (p : ∀ a, Point u k t a (Y a) (j a) (A a))
    {i l : I} (ne : i ≠ l) (e : ∀ b, u b (Y i b) ≤ u b (Y l b)) :
    j i = l ∧ j l = i := by
  have back := (p i).po _ (p l).part.1 e
  have active (i l : I) (ne : i ≠ l) (h : u i (Y i i) ≤ u i (Y l i)) : j l = i := by
    by_contra n
    have c := (p l).small i ne (Ne.symm n)
    have w := (p i).own
    have sub : Y l i ⊂ (Set.univ : Set G) := by
      refine ⟨subset_univ _,fun b ↦ ?_⟩
      have z := ncard_le_ncard (show Y i i ⊆ Y l i from (subset_univ _).trans b)
      omega
    obtain ⟨g,_,o⟩ := not_subset.mp sub.2
    have r := (p i).top (insert g (Y l i)) (by rw [ncard_insert_of_notMem o]; omega)
    exact (m i (ssubset_insert o)).not_ge (r.trans h)
  exact ⟨active l i ne.symm (back l),active i l ne (e i)⟩

end FairMany.Weave
