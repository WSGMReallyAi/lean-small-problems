module

public import LeanSmallProblems.FairFlexible

/-! Simultaneous obstructions on the same stock, and guarantees
allowing exceptions in the ordering of ordinary triples. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k d : ℕ}

/-- Every choice among ties must reuse a good. The same pool also
exhibits a Hall deficiency for one-good supplements. -/
def Collision (u : I → Set G → R) (Z : I → Set G) (P : Set G) (r : ℕ) :=
  let S := Seekers u Z P r
  (∀ X, (∀ i ∈ S, X i ⊆ P ∧ (X i).ncard = r) → Protects u X P r S →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (X i ∩ X j).Nonempty) ∧
  ∃ A ⊆ Big Z ∪ S, (Boosters u Z P r A).ncard < A.ncard

/-- No prior stock or reference allocation is required as input. -/
theorem necessary_collision (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (dk : d ≤ k) (wide : 3 * d ≤ k + 10) (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ b Z r, Nat.card G = Nat.card I + k + b ∧ b ≤ d ∧ Limited u Z 2 ∧
      0 < (Big Z).ncard ∧ (Big Z).ncard + r = b + 2 ∧ 3 ≤ r ∧
      (Free Z).ncard + 2 = k + r ∧ (Rigid Z ∅).ncard + (Big Z).ncard = Nat.card I ∧
      (∀ t, Rigid Z ∅ ⊆ survivors u t) ∧
      (∀ A ⊆ Rigid Z ∅, A.Nonempty → A.ncard < (admirers u (Rigid Z ∅) A).ncard) ∧
      ∀ P ⊆ Free Z, P.ncard + 2 = b + r → Collision u Z P r := by
  obtain ⟨b,Z,e,_,_,hz,_,_,ac,low,sz⟩ := crowded_optimum hu hk dk m no
  let r := b + 2 - (Big Z).ncard
  have hr : (Big Z).ncard + r = b + 2 := by unfold r; omega
  have := hz.two_stock e
  refine ⟨b,Z,r,e,by omega,hz,by omega,hr,by omega,by omega,sz,ac.survive low,
    fun _ a n ↦ ac.strict_hall low a n,?_⟩
  intro P sub card
  refine ⟨?_,hz.booster_gap hu e (by omega) hr (by omega) no sub (by omega)⟩
  intro X pick best
  have c := hz.no_packing hu e (by omega) hr (by omega) no (by omega) sub card rfl pick best
  unfold Separate at c
  push Not at c
  obtain ⟨i,a,j,y,x,v,w,ne⟩ := c
  exact ⟨i,a,j,y,ne,x,v,w⟩

/-- For n+10, test singleton cuts only above size n-4. At four roots
it suffices to pass either the package test or the supplement test. -/
theorem ten_overlap (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (cut : ∀ H ⊆ survivors u (Nat.card G), Nat.card I < H.ncard + 4 →
      H.ncard < Nat.card I → ∃ A ⊆ H, A.Nonempty ∧ (admirers u H A).ncard ≤ A.ncard)
    (test : ∀ Z, Limited u Z 2 → (Big Z).ncard = 4 → (Free Z).ncard = 6 →
      ¬ Collision u Z (Free Z) 3) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y := by
  by_contra no
  obtain ⟨b,Z,r,_,_,hz,_,_,_,_,_,survive,hall,c⟩ := necessary_collision (k := 5) (d := 5)
    hu (by decide) le_rfl (by decide) (by omega) no
  by_cases e : (Big Z).ncard = 4
  · have eq : r = 3 := by omega
    subst r
    exact test Z hz e (by omega) (c _ Subset.rfl (by omega))
  obtain ⟨A,a,t,f⟩ := cut _ (survive _) (by omega) (by omega)
  exact f.not_gt (hall _ a t)

/-- Goods outside C and the premium tier whose addition leaves C
strictly below the target triple A. -/
def WeakAdditions (v : Set G → R) (P C A : Set G) :=
  {x | x ∉ P ∧ x ∉ C ∧ v (insert x C) < v A}

/-- No tie assumption on triples. The number of weak additions is
tested only against triples whose pairs are dominated by C. -/
theorem flexible_tiers (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (P : Set G) (q : I)
    (room : P.ncard + d ≤ Nat.card I + 1)
    (single : ∀ i, i ≠ q → ∀ x ∉ P, ∀ y ∉ P, u i {x} = u i {y})
    (high : ∀ i, i ≠ q → ∀ A ⊆ Pᶜ, A.ncard = 3 → ∀ x ∈ P, u i A ≤ u i {x})
    (add : ∀ i, i ≠ q → ∀ C ⊆ Pᶜ, C.ncard = 2 → ∀ A ⊆ Pᶜ, A.ncard = 3 →
      Disjoint C A → (∀ D ⊆ A, D.ncard = 2 → u i D ≤ u i C) →
      (WeakAdditions (u i) P C A).ncard + d ≤ k + 2) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨b,Z,e,_,_,hz,_,_,ac,low,sz⟩ := crowded_optimum hu hk dk m no
  have := ncard_add_ncard_compl P
  have inc := priority_contains (H := Rigid Z ∅) hu (by omega) (by omega)
    single high (fun _ a n ↦ ac.strict_hall low a n)
  have := ncard_le_ncard inc
  have eq : Rigid Z ∅ = P := eq_of_subset_of_ncard_le inc (by omega)
  have stock := hz.two_stock e
  have free : Free Z ⊆ Pᶜ := by
    rw [← eq]; rintro x f ⟨i,_,z⟩; exact f i z
  have top (i) (ne : i ≠ q) (t) (s : t ∉ Big Z) (A) (a : A ⊆ Free Z) (c : A.ncard = 3) :
      u i A ≤ u i (Z t) := by
    obtain ⟨x,z⟩ := hz.ne t
    have p : x ∈ P := by rw [← eq]; exact ⟨t,by simp [s],z⟩
    exact (high i ne A (a.trans free) c x p).trans ((hu i).monotone (singleton_subset_iff.mpr z))
  obtain ⟨i,bi,ne,large⟩ := hz.miss_edge hu e (by omega) (by omega) no top
  obtain ⟨X,g,w⟩ := best_packages u (Free Z) 3 (by omega)
  have c : Z i ⊆ Pᶜ := by
    rw [← eq]
    rintro x a ⟨j,t,z⟩
    exact t (.inr (hz.alloc a z ▸ bi))
  have two : (Z i).ncard = 2 := by
    have := hz.cap i
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne i)
    change (Z i).ncard ≠ 1 at bi
    omega
  have bound := add i ne (Z i) c two (X i) ((g i).1.trans free) (g i).2
    (disjoint_left.mpr fun _ z a ↦ (g i).1 a i z)
    (fun D a t ↦ hz.localBest.free_safe hu hz.toGood (free_low low) (a.trans (g i).1) t.le i)
  have sub : Miss (u i) (Z i) (Free Z) 3 ⊆ WeakAdditions (u i) P (Z i) (X i) := by
    rintro x ⟨out,A,a,t,h⟩
    have gain := h.trans_le (w i (mem_univ _) A a t)
    refine ⟨fun p ↦ ?_,out,gain⟩
    exact gain.not_ge ((high _ ne _ ((g i).1.trans free) (g i).2 _ p).trans
      ((hu i).monotone (singleton_subset_iff.mpr (mem_insert x _))))
  have := ncard_le_ncard sub
  omega

end FairMany
