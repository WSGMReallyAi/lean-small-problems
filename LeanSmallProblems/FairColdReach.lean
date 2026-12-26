module

public import LeanSmallProblems.FairColdProfile

/-! The people reached from an overfull owner by singleton handoffs
can be protected while matching all the individually acceptable goods. -/
@[expose] public section
namespace FairMany.Cold
open Set Growing Front Ceiling Margin Space

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

noncomputable def zone (u : I → Set G → R) (F X : I → Set G) (i : I) :=
  Reach u F (offer X (Big X)) i

lemma inside (u : I → Set G → R) (F X : I → Set G) (i : I) :
    i ∈ zone u F X i := root_mem _ _ _ _

variable [Finite I] [Finite G]

/-- Any acceptable package held by the root and usable by the end of
an alternating path must pay for the whole root package, less slack. -/
theorem cost (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (x : Feasible X) (m : Meets u F X) (z : q ∈ zone u F X i)
    (s : A ⊆ pool X i) (p : u q (F q) ≤ u q A) :
    (pool X i).ncard ≤ A.ncard + h := by
  obtain ⟨Y,y,t,_,_,a⟩ := Space.direct v x m z s p
  have := l _ y t
  unfold pool
  rw [ncard_union_eq (vacant X i)]
  omega

theorem blocked (l : Cap u F 1) (v : ∀ j, u j ∅ < u j (F j))
    (x : Large u F k i X) (s : A ⊆ X i) (p : u q (F q) ≤ u q A)
    (a : A.ncard ≤ k) : q ∉ zone u F X i := by
  intro d
  have := cost l v x.part.1 x.base d (s.trans subset_union_left) p
  have := ncard_le_ncard (show X i ⊆ pool X i from subset_union_left)
  have := x.size
  omega

theorem full_zone (l : Cap u F 1) (b : Base u (fun _ ↦ k + 1) F)
    (x : Large u F k i X) (hk : 0 < k) : Net u F i (zone u F X i) := by
  have g : i ∈ Big X := by
    change (X i).ncard ≠ 1
    rw [x.size]; omega
  refine ⟨inside _ _ _ _,X,x.base,?_⟩
  intro q w a t
  obtain ⟨j,d⟩ := x.part.2 a
  have n : j ∉ Big X := by
    intro e
    by_cases r : i = j
    · subst j
      exact blocked l b.pos x (singleton_subset_iff.mpr d) t
        (by rw [ncard_singleton]; exact hk) w
    obtain ⟨Y,y,m,_,_,f⟩ := far_free b.pos x.part.1 x.base
      ⟨q,w,t⟩ e d r (b.cap j) x.size (empty_subset _) (by simp)
    have := l _ y m
    omega
  obtain ⟨a',e⟩ := ncard_eq_one.mp (show (X j).ncard = 1 from by_contradiction n)
  have r : X j = {a} := by simp [e,show a = a' by simpa [e] using d]
  exact ⟨j,closed_reach _ _ _ _ q w j (by rw [offer_eq X n,r]; exact t),
    fun p ↦ n (p.symm ▸ g),r⟩

omit [Finite I] [Finite G] in
lemma shieldMatching (m : Meets u F Y)
    (w : ∀ a ∈ hot u F, ∃ j ∉ D, Y j = {a}) (x : Net u F i S)
    (n : Disjoint D S) :
    ∃ W, Meets u F W ∧ ∀ a ∈ hot u F, ∃ j ∉ insert i D, W j = {a} := by
  classical
  obtain ⟨d,X,t,p⟩ := x
  let W := fun j ↦ if j ∈ S then X j else Y j
  have f : Meets u F W := by
    intro j; by_cases r : j ∈ S
    · simp [W,r,t j]
    simp [W,r,m j]
  refine ⟨W,f,?_⟩
  intro a h
  obtain ⟨j,e,g⟩ := w _ h
  by_cases z : j ∈ S
  · obtain ⟨r,u,v,s⟩ := p j z a (by rw [← g]; exact m j)
    exact ⟨r,fun q ↦ q.elim v (fun b ↦ disjoint_left.mp n b u),by simp [W,u,s]⟩
  exact ⟨j,fun q ↦ q.elim (fun t ↦ z (t.symm ▸ d)) e,by simp [W,z,g]⟩

omit [Finite G] in
theorem pair_avoid (v : ∀ j, u j ∅ < u j (F j)) (g : ∀ j, Short u F j)
    (x : Net u F i S) (t : q ∉ S) : Avoid u F {i,q} := by
  obtain ⟨_,Y,m,d⟩ := Space.net v (g q)
  have w : ∀ a ∈ hot u F, ∃ j ∉ ({q} : Set I), Y j = {a} := by
    rintro a ⟨l,_,e⟩
    obtain ⟨j,_,n,b⟩ := d l (g l) a e
    exact ⟨j,n,b⟩
  obtain ⟨W,y,r⟩ := shieldMatching m w x (disjoint_singleton_left.mpr t)
  exact avoid y r

end FairMany.Cold
