module

public import LeanSmallProblems.FairAxisClaim

/-! Singleton matching shortage for a failed owner when at most one
agent can be strictly above the floor. No upper bound on singleton
utilities is used. -/
@[expose] public section
namespace FairMany.Axis
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k : ℕ} {A B : Set G} {a : G}

variable [Finite I] [Finite G]

lemma leave_one (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible Y)
    (g : ∀ l, l ≠ q → u l (F l) ≤ u l (Y l)) (w : a ∈ Y q)
    (d : u q (F q) ≤ u q {a}) (s : 2 ≤ (Y q).ncard) :
    ∃ b ∈ Y q, Safe u F {b} := by
  obtain ⟨b,h,n⟩ := (ncard_pos (s := Y q \ {a}) (by toFinite_tac)).mp
    (by rw [ncard_sdiff_singleton_of_mem w]; omega)
  exact ⟨b,h,safe_drop z hu v x g (singleton_subset_iff.mpr w) d h n⟩

theorem move_one (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible Y)
    (g : ∀ l, l ≠ q → u l (F l) ≤ u l (Y l)) (c : Enough u F j b)
    (n : j ≠ q) (w : a ∈ Y j) (d : u q (F q) ≤ u q {a})
    (s : b ≤ (Y q).ncard) (t : 2 ≤ (Y j).ncard) :
    ∀ l ∈ Y q, Safe u F {l} := by
  have m := (singleton_subset_iff.mpr w).trans (subset_union_right (s := Y q))
  obtain ⟨W,y,e,r,o⟩ := split_stock x n.symm m
  have u' (l) (h : l ≠ j) : u l (F l) ≤ u l (W l) := by
    by_cases b : l = q
    · rwa [b,e]
    rw [o l b h]
    exact g _ b
  have p := ncard_sdiff_add_ncard_of_subset m
  rw [← r,ncard_union_eq (disjoint_left.mpr fun _ v z ↦ n.symm (x v z)),
    ncard_singleton] at p
  intro l f
  apply safe_long z hu v y u' c (by omega)
  rw [r]
  exact ⟨Or.inl f,fun e ↦ n.symm (x f (by rwa [mem_singleton_iff.mp e]))⟩

lemma warm (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (x : Camp u F 1 {i} X)
    (c : ∀ l, Enough u F l (k + 1)) (hk : 0 < k)
    (e : (X i).ncard = k + 1) (f : Fails u X k (X i))
    (r : q ∈ Reach u F (offer X (Big X)) i)
    (g : j ∈ Big X) (w : a ∈ X j) : u q {a} < u q (F q) := by
  apply lt_of_not_ge
  intro d
  obtain ⟨Y,y,b,h,_,l⟩ := shift v x.feasible x.pay r
  have n (b) (s : b ∈ Y q) : ¬ Safe u F {b} :=
    threat x.pay f e (singleton_subset_iff.mpr (by rwa [← ‹Y q = X i›])) (ncard_singleton b).ge
  by_cases t : i = j
  · subst j
    obtain ⟨b,p,t⟩ := leave_one z hu v y h (by rwa [b]) d (by rw [b,e]; omega)
    exact n b p t
  obtain ⟨t',r⟩ := l j g t
  obtain ⟨a',w'⟩ := positive v x.pay i
  rw [← b] at w'
  exact n _ w' (move_one z hu v y h (c j) t' (by rwa [r]) d (by rw [b,e])
    (by rw [r]; exact two v x.pay g) _ w')

omit [Finite I] [Finite G] in
lemma only (x : Camp u F 1 {i} X) (g : i ∈ Big X) : high u F X ⊆ Big X := by
  rw [x.exact]; exact singleton_subset_iff.mpr g

omit [Finite I] in
lemma more (x : Camp u F 1 {i} X) (v : ∀ l, u l ∅ < u l (F l))
    (t : i ≠ j) (g : j ∈ Big X) : 2 ≤ units u F j (X j) := by
  have d := x.low (i := j) (show j ≠ i from t.symm)
  simpa [units,d] using two v x.pay g

theorem short (z : Limit u F 1) (hu : ∀ i, StrictMono (u i))
    (v : ∀ l, u l ∅ < u l (F l)) (x : Camp u F 1 {i} X)
    (c : ∀ l, Enough u F l (k + 1)) (hk : 0 < k) (f : Fails u X k (X i)) :
    Short u F i := by
  have a := fail_large hu f
  have b : i ∈ Big X := by change (X i).ncard ≠ 1; omega
  let L := Reach u F (offer X (Big X)) i
  refine ⟨L,X,root_mem _ _ _ _,x.pay,?_⟩
  intro q r l d
  obtain ⟨j,w⟩ := (x.part z hu).2 l
  have n : j ∉ Big X := by
    intro g
    by_cases e : (X i).ncard = k + 1
    · exact (warm z hu v x c hk e f r g w).not_ge d
    have y := Walk.route z hu x v (only x b) r g (c j) (singleton_subset_iff.mpr w) d
    have u' := units_hi (x.up _ (show i ∈ ({i} : Set I) from rfl))
    have s : units u F q {l} ≤ 1 := units_le.trans (ncard_singleton _).le
    by_cases t : i = j
    · have := y.1 t; omega
    have := y.2 t
    have := more x v t g
    omega
  obtain ⟨w',e⟩ := ncard_eq_one.mp (show (X j).ncard = 1 from by_contradiction n)
  have eq : X j = {l} := by simp [e,show l = w' by simpa [e] using w]
  exact ⟨j,closed_reach _ _ _ _ q r j (by rw [offer_eq X n,eq]; exact d),
    fun t ↦ n (t.symm ▸ b),eq⟩

end FairMany.Axis
