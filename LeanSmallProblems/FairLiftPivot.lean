module

public import LeanSmallProblems.FairLiftGroup

/-! The same pivot accepts every possible replacement. Failure of
joint strict improvement forces a reserve of exactly one, regardless of
how many agents or goods there are. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {i j l : I}
  {F W X Y : I → Set G} {E : Policy I G} {b : Stock I G} {S T : Set I} {K : I → ℕ}

def Pivot (u : I → Set G → R) (F : I → Set G) (T : Set I) (j : I) :=
  j ∈ T ∧ ∀ i, supports u F (insert i (T \ {j}))

structure Release (u : I → Set G → R) (F Y : I → Set G)
    (T : Set I) (j : I) (W : I → Set G) : Prop where
  feasible : Feasible W
  pay : Meets u F W
  holds : ∀ l, l ≠ j → u l (Y l) ≤ u l (W l)
  high : Improves u F W (T \ {j})
  spare : (Free W).ncard = 1
  drop : u j (W j) = u j (F j)
  level : ∀ l ∈ Block u F T, u l (W l) = u l (F l)

lemma keep (g : Improves u F Y T) (t : ∀ l, l ≠ j → u l (Y l) ≤ u l (W l)) :
    Improves u F W (T \ {j}) := fun l d ↦ (g l d.1).trans_le (t l d.2)

variable [Finite G] [Finite I]

theorem release (hu : ∀ i, StrictMono (u i)) (pos : positive E b)
    (r : Step u E b F F) (y : Partitioned Y) (p : Efficient u Y)
    (m : Meets u F Y) (g : Improves u F Y T) (d : (Block u F T).Nonempty)
    (e : j ∈ E Y) :
    b Y j = 1 ∧ Pivot u F T j ∧ ∃ W, Release u F Y T j W := by
  obtain ⟨i,h⟩ := d
  obtain ⟨W,⟨w,c,t⟩,a,_⟩ := r.reset (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) y p m e
  have z := pos Y j e
  have v := keep g t
  obtain ⟨jT,eq,n,_⟩ := spend hu h w a v (z.trans_le c)
  refine ⟨by omega,⟨jT,add hu w a v (z.trans_le c)⟩,W,w,a,t,v,n,eq,fun _ l ↦ ?_⟩
  exact (spend hu l w a v (z.trans_le c)).2.2.2

/-- There is no need to preserve outsiders' actual utilities here.
Keeping all floors and the other strict coordinates is sufficient. -/
theorem potential (hu : ∀ i, StrictMono (u i)) (d : (Block u F T).Nonempty)
    (w : Feasible W) (m : Meets u F W) (g : Improves u F W (T \ {j}))
    (n : 0 < (Free W).ncard) : Pivot u F T j ∧ (Free W).ncard = 1 := by
  obtain ⟨_,h⟩ := d
  have q := spend hu h w m g n
  exact ⟨⟨q.1,add hu w m g n⟩,q.2.2.1⟩

theorem limit (hu : ∀ i, StrictMono (u i)) (d : (Block u F T).Nonempty)
    (m : Meets u F Y) (g : Improves u F Y T) (c : Reflow u Y j 1 W) :
    u j (W j) ≤ u j (F j) := by
  obtain ⟨i,h⟩ := d
  apply le_of_not_gt
  intro a
  have w : Meets u F W := by
    intro l
    by_cases e : l = j
    · subst l; exact a.le
    exact (m l).trans (c.2.2 _ e)
  exact a.ne' (spend hu h c.1 w (keep g c.2.2) c.2.1).2.1

theorem row (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (y : Partitioned Y) (p : Efficient u Y) (m : Meets u F Y)
    (g : Improves u F Y T) (d : (Block u F T).Nonempty)
    (e : j ∈ E Y) : OwnerRow u (K j) F j 1 Y :=
  ⟨y,p,m,v.sound Y e,fun _ ↦ limit hu d m g⟩

variable [Nonempty I]

theorem pivot (hu : ∀ i, StrictMono (u i)) (pos : positive E b)
    (r : Step u E b F F) (n : ¬ clear u E F)
    (s : supports u F T) (d : (Block u F T).Nonempty) :
    ∃ Y j, Partitioned Y ∧ Efficient u Y ∧ Meets u F Y ∧ Improves u F Y T ∧
      j ∈ E Y ∧ b Y j = 1 ∧ Pivot u F T j ∧ ∃ W, Release u F Y T j W := by
  obtain ⟨X,x,m,g⟩ := s
  obtain ⟨Y,y,c,p,t⟩ := extend hu x
  have a : Meets u F Y := fun i ↦ (m i).trans (t i)
  have z : Improves u F Y T := fun i e ↦ (g i e).trans_le (t i)
  obtain ⟨j,e⟩ : (E Y).Nonempty := by_contradiction fun h ↦
    n ⟨Y,⟨y,c⟩,p,a,not_nonempty_iff_eq_empty.mp h⟩
  exact ⟨Y,j,⟨y,c⟩,p,a,z,e,release hu pos r ⟨y,c⟩ p a z d e⟩

/-- If every reallocation can free two goods, all floors can be
strictly beaten at once. No comparison between bundle sizes is used. -/
theorem all_strict (hu : ∀ i, StrictMono (u i)) (double : ∀ Y, ∀ j ∈ E Y, 2 ≤ b Y j)
    (a : Ready u E b F) (n : ¬ clear u E F) : supports u F univ := by
  obtain ⟨X,x,g⟩ := a.1
  have h : supports u F ∅ := ⟨X,x,g,by simp [Improves]⟩
  obtain ⟨T,t,m⟩ := Set.Finite.exists_maximalFor id {S | supports u F S}
    (by toFinite_tac) ⟨∅,h⟩
  by_cases e : T = univ
  · exact e ▸ (show supports u F T from t)
  obtain ⟨i,r⟩ := nonempty_compl.mpr e
  have d : i ∈ Block u F T := fun y ↦ r ((show insert i T ⊆ T from m (j := insert i T)
    y (subset_insert _ _)) (mem_insert i _))
  have p : positive E b := fun Y j f ↦ Nat.lt_of_succ_le (le_trans (by decide) (double Y j f))
  obtain ⟨Y,j,_,_,_,_,z,v,_⟩ := pivot hu p a.2 n t ⟨i,d⟩
  have := double Y j z
  omega

end FairMany.Raise
