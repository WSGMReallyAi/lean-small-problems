module

public import LeanSmallProblems.FairSpaceCount

/-! Free-singleton updates at a maximum stock preserve exactly the
people with a singleton shortage. All their floors can stay unchanged. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

structure Stage (u : I → Set G → R) (F H : I → Set G) (h : ℕ) : Prop where
  rise : Meets u F H
  fixed : ∀ l ∈ tightGroup u F, u l (H l) = u l (F l)
  same : tightGroup u H = tightGroup u F
  stock : Room u H h

structure Final (u : I → Set G → R) (F H : I → Set G) (h : ℕ) : Prop
    extends Stage u F H h where
  calm : ∀ X, Feasible X → Meets u H X → h ≤ (Free X).ncard → ∀ a ∈ Free X, Safe u H {a}

lemma Stage.att (p : Stage u F H h) : attainable u H := by
  obtain ⟨Y,x,m,_⟩ := p.stock
  exact ⟨Y,x,m⟩

lemma Stage.live (p : Stage u F H h) (v : ∀ l, u l ∅ < u l (F l)) (l : I) :
    u l ∅ < u l (H l) := (v l).trans_le (p.rise l)

lemma Stage.trans (p : Stage u F H h) (q : Stage u H X h) : Stage u F X h :=
  ⟨fun l ↦ (p.rise l).trans (q.rise l),fun l t ↦ (q.fixed l (by rwa [p.same])).trans
    (p.fixed l t),q.same.trans p.same,q.stock⟩

lemma Stage.cap (p : Stage u F H h) (c : Enough u F i b) (r : i ∈ tightGroup u F) :
    Enough u H i b := fun A d t ↦ (p.fixed _ r).le.trans (c A d (t.lower p.rise))

variable [Finite I]

theorem equal_group (v : ∀ l, u l ∅ < u l (F l)) (m : Meets u F H)
    (e : ∀ l, l ≠ i → u l (H l) = u l (F l))
    (t : ¬ Short u F i) (r : ¬ Short u H i) :
    tightGroup u H = tightGroup u F := by
  apply Subset.antisymm
  · intro q g
    exact ((net (fun l ↦ (v l).trans_le (m l)) (q := q) g).same (H := F) fun l d ↦
      (e l (fun a ↦ r (a ▸ d))).symm).short
  intro q g
  exact ((net v (q := q) g).same (H := H) fun l d ↦ e l (fun a ↦ t (a ▸ d))).short

variable [Finite G]

theorem promote (l : Cap u F h) (v : ∀ j, u j ∅ < u j (F j))
    (x : Feasible X) (m : Meets u F X) (s : h ≤ (Free X).ncard)
    (d : a ∈ Free X) (b : u q (F q) < u q {a}) :
    ∃ H, Stage u F H h ∧ H q = {a} ∧ ∀ i, i ≠ q → H i = F i := by
  classical
  let H i := if i = q then ({a} : Set G) else F i
  have y : H q = {a} := by simp [H]
  have o (i) (n : i ≠ q) : H i = F i := by simp [H,n]
  have g : Meets u F H := by
    intro i
    by_cases e : i = q
    · rw [e,y]; exact b.le
    rw [o _ e]
  have out : ¬ Short u F q := fun r ↦ (l.excludes v x m s d r).not_ge b.le
  obtain ⟨W,w,f,_,_,z,t⟩ := put (F := H) (i := q) x
    ((singleton_subset_iff.mpr d).trans subset_union_right)
    (fun j n ↦ by rw [o _ n]; exact m _) (by rw [y])
  have w' : Meets u F W := fun j ↦ (g _).trans (f j)
  have u' := Axis.size_pos v m q
  have := l W w w'
  rw [ncard_singleton] at t
  have r : h ≤ (Free W).ncard := by omega
  have keep : ¬ Short u H q := by
    intro shorts
    obtain ⟨p,k,e⟩ := shorts.seen w f
    obtain ⟨c,j⟩ := ncard_eq_one.mp (show (X q).ncard = 1 by omega)
    have y' : c ∈ X q := by rw [j]; exact rfl
    have free : c ∈ Free W := z ⟨Or.inl y',fun e ↦ d q (mem_singleton_iff.mp e ▸ y')⟩
    exact l.constrain v w w' r k ⟨q,lower_reach g e,by rw [← j]; exact m _⟩ (Or.inr free)
  have same := equal_group v g (i := q) (fun i d ↦ by rw [o _ d]) out keep
  exact ⟨H,⟨g,fun i e ↦ by rw [o i (fun t ↦ out (t ▸ e))],same,W,w,f,r⟩,y,o⟩

theorem final (v : ∀ l, u l ∅ < u l (F l)) (l : Cap u F h) (r : Room u F h) :
    ∃ H, Final u F H h := by
  have f : Stage u F F h := ⟨fun _ ↦ le_rfl,fun _ _ ↦ rfl,rfl,r⟩
  obtain ⟨H,b,e⟩ := Set.Finite.exists_maximalFor (fun X : I → Set G ↦ fun j ↦ u j (X j))
    {X | Stage u F X h} (by toFinite_tac) ⟨F,f⟩
  change Stage u F H h at b
  refine ⟨H,b,?_⟩
  intro X x m s a d q
  apply le_of_not_gt
  intro n
  obtain ⟨L,w,z,_⟩ := promote (l.lower b.rise) (b.live v) x m s d n
  exact n.not_ge (by rw [← z]; exact e (j := L) (b.trans w) w.rise q)

end FairMany.Space
