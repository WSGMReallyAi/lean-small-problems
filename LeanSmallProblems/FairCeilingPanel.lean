module

public import LeanSmallProblems.FairCeilingMatch

/-! Protect those outside the singleton shortage first. Every individual
good in a bundle reaching the common ceiling will be safe at once. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {j q : I} {h k : ℕ} {z : G} {A : Set G} {S : Set I}

lemma Enough.mono (hu : ∀ i, StrictMono (u i)) (c : Enough u F j h) (e : h ≤ k) :
    Enough u F j k :=
  fun _ b a ↦ c.le hu a (e.trans b.ge)

variable [Finite G]

lemma price (hu : ∀ i, StrictMono (u i)) (x : Panel u F S X)
    (g : j ∉ S) (p : q ∈ S) (c : Enough u F j h)
    (a : A ⊆ X j) (v : u q (X q) < u q A) :
    (X q).ncard + (X j).ncard < A.ncard + h := by
  have e : q ≠ j := fun b ↦ g (b ▸ p)
  obtain ⟨W,w,l,r,o⟩ := split_stock x.part.1 e (a.trans subset_union_right)
  have d := ncard_sdiff_add_ncard_of_subset (a.trans (subset_union_right (s := X q) (t := X j)))
  rw [← r,ncard_union_eq (disjoint_left.mpr fun _ x' y ↦ e (x.part.1 x' y))] at d
  by_contra! b
  have val (i) (n : i ≠ j) : u i (X i) ≤ u i (W i) := by
    by_cases z : i = q
    · rw [z,l]; exact v.le
    rw [o i z n]
  have avail : Available u F j (W j) :=
    ⟨W,w,Subset.rfl,fun i z ↦ (x.base i).trans (val i z)⟩
  have m : Meets u F W := by
    intro i
    by_cases z : i = j
    · rw [z]; exact c.le hu avail (by omega)
    exact (x.base i).trans (val i z)
  have t := x.top W w m (fun i z ↦ val i fun b ↦ g (b ▸ z)) q p
  exact v.not_ge (l ▸ t : u q A ≤ u q (X q))

variable [Finite I]

/-- A closed singleton shortage and an interchangeable big bundle
are enough. Only the donor needs a bound in this lemma. -/
theorem Tight.guard (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (x : Panel u F {i | ¬ Short u F i} X) (s : Short u F j)
    (b : j ∈ Big X) (c : Enough u F j (X j).ncard) (w : z ∈ X j) :
    Safe u X {z} := by
  intro q
  by_cases g : Short u F q
  · obtain ⟨p,l,r⟩ := g.seen x.part.1 x.base
    have := t.two x.base l
    exact (t.exclude hu x.part.1 x.base r b c (by omega) w).le.trans (x.base q)
  apply le_of_not_gt
  intro v
  have y := price hu x (j := j) (fun n ↦ n s) (show q ∈ {i | ¬ Short u F i} from g)
    c (singleton_subset_iff.mpr w) v
  have := (ncard_pos (by toFinite_tac)).mpr (t.nonempty x.base q)
  rw [ncard_singleton] at y
  omega

/-- All allocations on the indicated projected frontier work. -/
theorem Tight.panel (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (c : ∀ i, Enough u F i h) (x : Panel u F {i | ¬ Short u F i} X)
    (b : 2 ≤ h) :
    (∀ j, (X j).ncard ≤ h) ∧ ∀ j, (X j).ncard = h → ∀ z ∈ X j, Safe u X {z} := by
  refine ⟨fun i ↦ t.bound x.part.1 x.base (c i),?_⟩
  intro i v z w
  have g : i ∈ Big X := by change (X i).ncard ≠ 1; omega
  have s : Short u F i := t.short hu x.part.1 x.base g fun j l ↦
    (c j).mono hu (by have := t.two x.base l; omega)
  exact t.guard hu x s g (v.symm ▸ c i) w

theorem Tight.fair [Nonempty I] (t : Tight u F) (hu : ∀ i, StrictMono (u i)) (b : 0 < k)
    (c : ∀ i, Enough u F i (k + 1)) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ UniformEF k u X ∧
      (∀ j, (X j).ncard ≤ k + 1) ∧
      ∀ j, (X j).ncard = k + 1 → ∀ z ∈ X j, Safe u X {z} := by
  obtain ⟨X,x⟩ := Front.panel hu t.feasible {i | ¬ Short u F i}
  obtain ⟨s,g⟩ := t.panel hu c x (by omega)
  refine ⟨X,x.part,x.po,x.base,?_,s,g⟩
  intro j
  by_cases a : (X j).ncard ≤ k
  · exact ⟨X j,Subset.rfl,a,fun i ↦ (hu i).monotone (by simp)⟩
  have e : (X j).ncard = k + 1 := by have := s j; omega
  obtain ⟨z,w⟩ := t.nonempty x.base j
  exact ⟨X j \ {z},sdiff_subset,by rw [ncard_sdiff_singleton_of_mem w,e]; omega,
    (g j e z w).down (fun i ↦ (hu i).monotone) (by grind)⟩

end FairMany.Ceiling
