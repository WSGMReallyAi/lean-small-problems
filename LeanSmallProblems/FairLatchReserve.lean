module

public import LeanSmallProblems.FairLatchFloor

/-! A sharp necessary condition on all proper protected groups. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable {U V : Set G} {Q : I → Set G}


/-- An extra good, or an available replacement for a singleton holder.
Both refer to the very same payment of all the benchmarks in D. -/
def Alternative (u : I → Set G → R) (k : ℕ) (D : Set I) (W : I → Set G) :=
  k + 1 ≤ (Free W).ncard ∨
    ∃ q ∈ D, (W q).ncard = 1 ∧ ∃ a ∈ Free W, Pays (u q) k {a}

variable [Finite I] [Finite G] [Nonempty I]

theorem any_reserve (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (o : Dᶜ.Nonempty) (n : ¬ Solution u k) :
    ∃ W, Feasible W ∧ (∀ i, (W i).Nonempty) ∧
      (∀ i ∈ D, Pays (u i) k (W i)) ∧ k ≤ (Free W).ncard ∧ Alternative u k D W := by
  obtain ⟨_,f,_,v⟩ := all_groups hu p n
  obtain ⟨H,h,e⟩ := v _ o
  have good (W) (m : Meets u H W) (i) (d : i ∈ D) : Pays (u i) k (W i) :=
    ((f i).2 _).mpr (by rw [← e i (notMem_compl_iff.mpr d)]; exact m i)
  by_cases a : Space.Cap u H k
  · obtain ⟨W,w,m,y,q,j,_,b,g,t,r⟩ := h.escape hu p n a
    refine ⟨W,w,Axis.positive h.live m,good W m,y.ge,Or.inr
      ⟨q,notMem_compl_iff.mp j,b,g,t,?_⟩⟩
    exact ((f q).2 _).mpr (by rw [← e q j]; exact r)
  unfold Space.Cap at a
  push Not at a
  obtain ⟨W,w,m,y⟩ := a
  exact ⟨W,w,Axis.positive h.live m,good W m,y.le,Or.inl y⟩

theorem net_reserve (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (o : Dᶜ.Nonempty) (f : Benchmarks u k F) (s : ∀ i ∈ D, Space.Net u F i D)
    (n : ¬ Solution u k) : Room u k D := by
  obtain ⟨X,bx,⟨Z,z,g⟩,_⟩ := all_groups hu p n
  have a : attainable u F := by
    refine ⟨Z,z,fun i ↦ ((f i).2 _).mp ⟨X i,?_,g i⟩⟩
    exact (bx i).1
  obtain ⟨H,h,e⟩ := f.openGroup hu a o
  have q (i) (b : i ∈ D) : H i = F i := e i (notMem_compl_iff.mpr b)
  obtain ⟨W,w,m,t⟩ := h.more hu p n (fun j r ↦
    ((s j (notMem_compl_iff.mp r)).same (H := H) (fun i b ↦ by rw [q i b])).short)
  classical
  choose a ha using Axis.positive h.live m
  let Y i := if i ∈ D then W i else {a i}
  have sub (i) : Y i ⊆ W i := by
    unfold Y
    split
    · exact Subset.rfl
    exact singleton_subset_iff.mpr (ha i)
  refine ⟨Y,fun _ _ _ s r ↦ w (sub _ s) (sub _ r),
    fun i ↦ ⟨a i,by by_cases d : i ∈ D <;> simp [Y,d,ha]⟩,fun i r ↦ by simp [Y,r],?_,?_⟩
  · intro i r
    exact ((f i).2 _).mpr (by rw [← q i r]; simpa [Y,r] using m i)
  exact t.trans (ncard_le_ncard (show Free W ⊆ Free Y from
    fun _ c i d ↦ c i (sub _ d)))

end FairMany.Ceiling
