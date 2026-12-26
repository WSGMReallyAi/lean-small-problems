module

public import LeanSmallProblems.FairWalkLocal
public import LeanSmallProblems.FairCeilingTest

/-! Replacing a payment by a free bundle. Even with different
utilities the strict recipients and spare items pay the same rate. -/
@[expose] public section
namespace FairMany.Axis
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k : ℕ} {A B : Set G} {a : G}

lemma positive (v : ∀ l, u l ∅ < u l (F l)) (m : Meets u F X) (i) :
    (X i).Nonempty := by
  by_contra! e
  exact (v i).not_ge (e ▸ m i : u i (F i) ≤ u i ∅)

lemma put (x : Feasible X) (s : A ⊆ X i ∪ Free X)
    (g : ∀ l, l ≠ i → u l (F l) ≤ u l (X l)) (v : u i (F i) ≤ u i A) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ Y i = A ∧ (∀ l, l ≠ i → Y l = X l) ∧
      (X i ∪ Free X) \ A ⊆ Free Y := by
  classical
  let Y (l : I) := if l = i then A else X l
  have e : Y i = A := by simp [Y]
  have r (l) (t : l ≠ i) : Y l = X l := by simp [Y,t]
  have d (l) (t : l ≠ i) (a) (w : a ∈ Y l) : a ∉ X i ∪ Free X := by
    rw [r l t] at w
    exact fun b ↦ b.elim (fun y ↦ t (x w y)) (fun y ↦ y l w)
  refine ⟨Y,?_,?_,e,r,?_⟩
  · intro l j a y z
    by_cases p : l = i
    · by_contra b
      rw [p,e] at y
      exact d j (p ▸ Ne.symm b) a z (s y)
    by_cases q : j = i
    · rw [q,e] at z
      exact False.elim (d l p a y (s z))
    rw [r l p] at y
    rw [r j q] at z
    exact x y z
  · intro l
    by_cases t : l = i
    · rwa [t,e]
    rw [r l t]
    exact g _ t
  intro a t l w
  by_cases b : l = i
  · rw [b,e] at w
    exact t.2 w
  exact d _ b a w t.1

variable [Finite I] [Finite G]

omit [Finite I] in
lemma size_pos (v : ∀ l, u l ∅ < u l (F l)) (m : Meets u F X) (i) :
    0 < (X i).ncard := (ncard_pos (by toFinite_tac)).mpr (positive v m i)

omit [Finite I] in
lemma two (v : ∀ l, u l ∅ < u l (F l)) (m : Meets u F X) (r : i ∈ Big X) :
    2 ≤ (X i).ncard := by
  have := size_pos v m i
  change (X i).ncard ≠ 1 at r
  omega

theorem price (z : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Face u F h X)
    (s : A ⊆ X i ∪ Free X) (v : u i (F i) ≤ u i A) :
    units u F i (X i) ≤ units u F i A := by
  let := Fintype.ofFinite I
  have t := account (F := F) hu x.feasible
  rw [x.eq] at t
  have y : Walk.Best u F X (units u F) := by
    intro W e m
    have := z.lower hu e m
    omega
  obtain ⟨Y,f,m,e,r,_⟩ := put x.feasible s (fun l _ ↦ x.pay l) v
  have := y.one (f := Equiv.refl I) f m i fun l g ↦ by rw [r l g]; exact le_rfl
  rwa [e] at this

theorem spare (z : Limit u F h) (hu : ∀ i, StrictMono (u i)) (x : Face u F h X)
    (v : ∀ l, u l ∅ < u l (F l)) (s : a ∈ Free X) (w : u i (F i) < u i {a}) :
    i ∈ high u F X ∧ (X i).ncard = 1 := by
  have y := price z hu x ((singleton_subset_iff.mpr s).trans subset_union_right) w.le
  rw [units_hi w,ncard_singleton] at y
  have := size_pos v x.pay i
  unfold units at y
  split at y
  · next b => exact ⟨b,by omega⟩
  omega

lemma safe (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (f : Feasible X) (m : Meets u F X)
    (s : a ∈ Free X) : Safe u F {a} := by
  have l := (ncard_pos (s := Free X) (by toFinite_tac)).mpr ⟨a,s⟩
  have := z.stock hu f m
  intro i
  by_contra! w
  have e := (spare z hu ⟨f,m,by omega⟩ v s w).1
  have := (ncard_pos (s := high u F X) (by toFinite_tac)).mpr ⟨i,e⟩
  omega


lemma safe_drop (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (f : Feasible X)
    (m : ∀ l, l ≠ i → u l (F l) ≤ u l (X l)) (s : A ⊆ X i)
    (d : u i (F i) ≤ u i A) (w : a ∈ X i) (n : a ∉ A) :
    Safe u F {a} := by
  obtain ⟨_,y,g,_,_,b⟩ := put f (s.trans subset_union_left) m d
  exact safe z hu v y g (b ⟨Or.inl w,n⟩)

theorem safe_long (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (f : Feasible X)
    (m : ∀ l, l ≠ i → u l (F l) ≤ u l (X l)) (c : Enough u F i b)
    (e : b < (X i).ncard) (w : a ∈ X i) : Safe u F {a} := by
  have t : Available u F i (X i \ {a}) := ⟨X,f,sdiff_subset,m⟩
  exact safe_drop z hu v f m sdiff_subset
    (c.le hu t (by rw [ncard_sdiff_singleton_of_mem w]; omega)) w (by simp)

end FairMany.Axis
