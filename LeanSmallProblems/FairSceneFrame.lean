module

public import LeanSmallProblems.FairDemandOrder

/-! Several partitions in one market. Large intersections prevent mixing
near-complete bundles from different partitions. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I G T : Type} {X : T → I → Set G} {K : T → Masks I G}
  {p : T → Table I} {b : ℕ} {i j l : I} {s t : T} {A B : Set G}

structure Frame (X : T → I → Set G) (p : T → Table I) (K : T → Masks I G) (b : ℕ) :
    Prop where
  full : ∀ t, Partitioned (X t)
  valid : ∀ t, Valid (p t)
  fits : ∀ t, Fits (p t) (X t) (K t)
  bound : ∀ t j S, p t j S ≤ b
  wide : ∀ t j s l, t ≠ s ∨ j = l → 2 * b < (X t j ∩ X s l).ncard

def Near (b : ℕ) (A B : Set G) := (A \ B).ncard ≤ b

def Claim (X : T → I → Set G) (K : T → Masks I G) (b : ℕ)
    (i : I) (A : Set G) (t : T) (j : I) :=
  Near b (X t j) A ∧
    ((j = i ∧ X t j ⊆ A) ∨ i ∉ covered (K t) j (X t j \ A))

def Ready (X : T → I → Set G) (K : T → Masks I G) (b : ℕ) (i : I) (A : Set G) :=
  ∃ t j, Claim X K b i A t j

lemma ready_own (X : T → I → Set G) (K : T → Masks I G) (b : ℕ) (t : T) (i : I) :
    Ready X K b i (X t i) := ⟨t,i,by simp [Near],.inl ⟨rfl,Subset.rfl⟩⟩

variable [Finite G]

lemma Ready.up (h : Ready X K b i A) (sub : A ⊆ B) : Ready X K b i B := by
  obtain ⟨t,j,c,u⟩ := h
  refine ⟨t,j,(ncard_le_ncard (sdiff_subset_sdiff_right sub)).trans c,?_⟩
  rcases u with ⟨rfl,z⟩|n
  · exact .inl ⟨rfl,z.trans sub⟩
  right
  rintro ⟨S,a,e⟩
  exact n ⟨S,a,e.trans (sdiff_subset_sdiff_right sub)⟩

namespace Frame

lemma separate (f : Frame X p K b) (a : Near b (X t j) A)
    (d : Near b (X s l) B) (h : Disjoint A B) : t = s ∧ j ≠ l := by
  have sub : X t j ∩ X s l ⊆ (X t j \ A) ∪ (X s l \ B) := by
    intro x z
    by_cases u : x ∈ A
    · exact .inr ⟨z.2,disjoint_left.mp h u⟩
    exact .inl ⟨z.1,u⟩
  have lim := (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add a d))
  by_contra! bad
  have e : t ≠ s ∨ j = l := by tauto
  have := f.wide t j s l e
  omega

lemma force (f : Frame X p K b) (c : Claim X K b i A t j)
    (z : p t j {i} = 0) : j = i ∧ X t j ⊆ A :=
  c.2.resolve_right fun h ↦ h ((f.fits t).free z A)

variable [Nontrivial I]

lemma identify (f : Frame X p K b) (a : Near b (X t j) A)
    (sub : A ⊆ X s l) : t = s ∧ j = l := by
  have diff (i : I) (e : l ≠ i) : t = s ∧ j ≠ i := by
    have d : Disjoint A (X s i) :=
      disjoint_left.mpr fun _ x y ↦ e ((f.full s).1 (sub x) y)
    exact f.separate a (by simp [Near] : Near b (X s i) (X s i)) d
  obtain ⟨i,h⟩ := exists_ne l
  exact ⟨(diff i h.symm).1,by_contra fun u ↦ (diff j (Ne.symm u)).2 rfl⟩

lemma unique (f : Frame X p K b) (e : X t i ⊆ X s i) : t = s :=
  (f.identify (by simp [Near] : Near b (X t i) (X t i)) e).1

lemma minimal (f : Frame X p K b) (h : Ready X K b i A)
    (sub : A ⊆ X t i) : X t i ⊆ A := by
  obtain ⟨s,j,c⟩ := h
  obtain ⟨rfl,rfl⟩ := f.identify c.1 sub
  exact (f.force c ((f.valid _).rows _).own).2

lemma rigid (f : Frame X p K b) {Y : I → Set G} (y : Feasible Y)
    (h : ∀ i, Ready X K b i (Y i)) : ∃ t, Y = X t := by
  classical
  choose a g c using h
  have diff {i j} (e : i ≠ j) : a i = a j ∧ g i ≠ g j :=
    f.separate (c i).1 (c j).1 (disjoint_left.mpr fun _ v w ↦ e (y v w))
  let z := Classical.arbitrary I
  let t := a z
  have one (i) : Claim X K b i (Y i) t (g i) := by
    have eq : a i = t := if e : i = z then congrArg a e else (diff e).1
    rw [← eq]; exact c i
  let U := {i | ¬ X t i ⊆ Y i}
  have all (i) : X t i ⊆ Y i := by
    by_contra w
    obtain ⟨l,m,r⟩ := (f.valid t).sink U ⟨i,w⟩
    have u : g l ∈ U := by
      by_cases e : g l = l
      · rwa [e]
      intro q
      have stay : X t (g l) ⊆ Y (g l) := q
      have exactNear : Near b (X t (g l)) (Y (g l)) := by
        simp [Near,sdiff_eq_empty.mpr stay]
      exact (f.separate (one l).1 exactNear
        (disjoint_left.mpr fun _ v d ↦ e (y d v))).2 rfl
    obtain ⟨e,d⟩ := f.force (one l) (r _ u)
    rw [e] at d
    exact m d
  refine ⟨t,funext fun i ↦ Subset.antisymm ?_ (all i)⟩
  intro x w
  obtain ⟨j,d⟩ := (f.full t).2 x
  exact y (all j d) w ▸ d

end Frame
end FairMany.Deletion
