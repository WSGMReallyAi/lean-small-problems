module

public import LeanSmallProblems.FairSpaceRoute

/-! An exit from the singleton matching frees any prescribed residual
package, with at most one item to avoid. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def Reserve (u : I → Set G → R) (F : I → Set G) (A : Set G) (s : ℕ) :=
  ∃ Y, Feasible Y ∧ Meets u F Y ∧ A ⊆ Free Y ∧ s ≤ (Free Y).ncard

def Link (u : I → Set G → R) (F X : I → Set G) (p : I) (a : G) :=
  ∃ q ∈ Reach u F (offer X (Big X)) p, u q (F q) ≤ u q {a}

lemma lost (x : Meets u F X) (g : p ∈ Big X) (t : ¬ Short u F p) :
    ∃ a, Link u F X p a ∧ (a ∈ Free X ∨ ∃ j ∈ Big X, a ∈ X j) := by
  by_contra n
  let L := Reach u F (offer X (Big X)) p
  apply t
  refine ⟨L,X,root_mem _ _ _ _,x,?_⟩
  intro q h a v
  have r : Link u F X p a := ⟨q,h,v⟩
  have b : a ∉ Free X := fun z ↦ n ⟨a,r,Or.inl z⟩
  obtain ⟨j,w⟩ := not_forall_not.mp b
  have e : j ∉ Big X := fun d ↦ n ⟨a,r,Or.inr ⟨j,d,w⟩⟩
  obtain ⟨y,f⟩ := ncard_eq_one.mp (show (X j).ncard = 1 from by_contradiction e)
  have eq : X j = {a} := by simp [f,show a = y by simpa [f] using w]
  exact ⟨j,closed_reach _ _ _ _ q h j (by rw [offer_eq X e,eq]; exact v),
    fun z ↦ e (z.symm ▸ g),eq⟩

variable [Finite I] [Finite G]

theorem local_free (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (r : Link u F X p a) (d : a ∈ X p ∪ Free X)
    (f : B ⊆ X p) (w : a ∉ B) :
    Reserve u F B ((Free X).ncard + ((X p).ncard - 1)) := by
  obtain ⟨q,t,b⟩ := r
  obtain ⟨Y,y,g,_,s,z⟩ := direct v x m t (singleton_subset_iff.mpr d) b
  rw [ncard_singleton] at z
  refine ⟨Y,y,g,fun l h ↦ s ⟨Or.inl (f h),fun e ↦ w (mem_singleton_iff.mp e ▸ h)⟩,?_⟩
  have := Axis.size_pos v m p
  omega

theorem far_free (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (r : Link u F X p a) (g : j ∈ Big X) (d : a ∈ X j) (n : p ≠ j)
    (c : Enough u F j (k + 1)) (e : (X p).ncard = k + s)
    (f : B ⊆ X p) (w : B.ncard ≤ s) :
    ∃ Y, Feasible Y ∧ Meets u F Y ∧ (Y j).ncard = k + 1 ∧ B ⊆ Free Y ∧
      (Free X).ncard + s + ((X j).ncard - 2) ≤ (Free Y).ncard := by
  obtain ⟨q,t,b⟩ := r
  have r := Axis.two v m g
  obtain ⟨Y,y,m,_,bj,bf,z⟩ := route v x m t g c (singleton_subset_iff.mpr d)
    b n f (by rw [ncard_singleton]; omega)
  rw [ncard_singleton] at z
  exact ⟨Y,y,m,bj,bf,by omega⟩

theorem release (v : ∀ l, u l ∅ < u l (F l)) (x : Feasible X) (m : Meets u F X)
    (c : ∀ j, Enough u F j (k + 1)) (e : (X p).ncard = k + s)
    (h : 0 < k) (l : 0 < s) (t : ¬ Short u F p) :
    ∃ a ∈ X p, ∀ B ⊆ X p, a ∉ B → B.ncard ≤ s →
      Reserve u F B ((Free X).ncard + s) := by
  obtain ⟨b,w⟩ := Axis.positive v m p
  obtain ⟨a,r,d⟩ := lost m (p := p) (by change (X p).ncard ≠ 1; omega) t
  by_cases z : a ∈ X p
  · refine ⟨a,z,fun B f g _ ↦ ?_⟩
    obtain ⟨_,y,m,q,p⟩ := local_free v x m r (Or.inl z) f g
    exact ⟨_,y,m,q,by omega⟩
  refine ⟨b,w,fun B f _ size ↦ ?_⟩
  rcases d with d|⟨j,g,d⟩
  · obtain ⟨_,y,m,q,p⟩ := local_free v x m r (Or.inr d) f (fun g ↦ z (f g))
    exact ⟨_,y,m,q,by omega⟩
  have n : p ≠ j := fun u ↦ z (u.symm ▸ d)
  obtain ⟨_,y,m,_,q,b⟩ := far_free v x m r g d n (c j) e f size
  exact ⟨_,y,m,q,by omega⟩

theorem Cap.constrain (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (x : Feasible X) (m : Meets u F X) (s : h ≤ (Free X).ncard)
    (g : p ∈ Big X) (r : Link u F X p a) : a ∉ X p ∪ Free X := by
  intro d
  obtain ⟨_,y,w,_,t⟩ := local_free v x m r d (empty_subset _) (notMem_empty _)
  have := l _ y w
  have := Axis.two v m g
  omega

theorem Cap.excludes (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (x : Feasible X) (m : Meets u F X) (s : h ≤ (Free X).ncard)
    (d : a ∈ Free X) (q' : Short u F q) : u q {a} < u q (F q) := by
  obtain ⟨p,g,r⟩ := q'.seen x m
  exact lt_of_not_ge fun b ↦ l.constrain v x m s g ⟨q,r,b⟩ (Or.inr d)

theorem Cap.large (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (x : Feasible X) (m : Meets u F X) (s : h ≤ (Free X).ncard)
    (c : ∀ j, Enough u F j (k + 1)) (b : 0 < k)
    (e : k < (X p).ncard) : Short u F p := by
  by_contra n
  obtain ⟨_,_,f⟩ := release v x m c (p := p) (s := (X p).ncard - k)
    (by omega) b (by omega) n
  obtain ⟨_,y,g,_,z⟩ := f _ (empty_subset _) (notMem_empty _) (by rw [ncard_empty]; omega)
  have := l _ y g
  omega

end FairMany.Space
