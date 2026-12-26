module

public import LeanSmallProblems.FairCeilingCost

/-! Comparing singleton matchings across different allocations.
A closed matching that omits a given recipient forces that recipient
to be reachable in every other allocation. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j p q : I} {h : ℕ} {z : G}

def Seen (u : I → Set G → R) (F X : I → Set G) : Set I :=
  {q | ∃ p ∈ Big X, q ∈ Reach u F (offer X (Big X)) p}

lemma seen_big (u : I → Set G → R) (F X : I → Set G) : Big X ⊆ Seen u F X :=
  fun p hp ↦ ⟨p,hp,root_mem _ _ _ _⟩

lemma seen_closed (u : I → Set G → R) (F X : I → Set G) :
    ClosedFor u F (offer X (Big X)) (Seen u F X) := by
  rintro i ⟨p,b,s⟩ l v
  exact ⟨p,b,closed_reach _ _ _ _ i s l v⟩

lemma single_of_outside (e : q ∉ Seen u F X) : ∃ x, X q = {x} :=
  ncard_eq_one.mp (by_contradiction fun h ↦ e (seen_big u F X h))

/-- Every singleton acceptable to S has already been matched in S
and the matching omits q. This certificate need not come from a
complete allocation. -/
def Short (u : I → Set G → R) (F : I → Set G) (q : I) :=
  ∃ (S : Set I) (Y : I → Set G), q ∈ S ∧ Meets u F Y ∧
    ∀ i ∈ S, ∀ z, u i (F i) ≤ u i {z} → ∃ l ∈ S, l ≠ q ∧ Y l = {z}

variable [Finite I]

theorem Short.seen (a : Short u F q) (f : Feasible X) (m : Meets u F X) :
    q ∈ Seen u F X := by
  classical
  obtain ⟨S,Y,d,v,s⟩ := a
  let T := S \ Seen u F X
  have pick (i : ↥T) : ∃ l : ↥T, l.val ≠ q ∧ Y l.val = X i.val := by
    obtain ⟨x,g⟩ := single_of_outside (show i.val ∉ Seen u F X from i.property.2)
    obtain ⟨l,b,c,r⟩ := s i.val i.property.1 x (by rw [← g]; exact m i.val)
    have o : l ∉ Seen u F X := by
      intro e
      have n : i.val ∉ Big X := fun t ↦ i.property.2 (seen_big u F X t)
      apply i.property.2
      apply seen_closed u F X l e i.val
      rw [offer_eq X n,g,← r]
      exact v l
    exact ⟨⟨l,b,o⟩,c,r.trans g.symm⟩
  choose g hg using pick
  have inj : Injective g := by
    intro i l e
    have c : X i.val = X l.val := by rw [← (hg i).2,e,(hg l).2]
    obtain ⟨x,r⟩ := single_of_outside (show i.val ∉ Seen u F X from i.property.2)
    exact Subtype.ext (f (show x ∈ X i.val by simp [r]) (show x ∈ X l.val by simp [← c,r]))
  by_contra e
  obtain ⟨l,b⟩ := Finite.surjective_of_injective inj ⟨q,d,e⟩
  exact (hg l).1 (congrArg Subtype.val b)

variable [Finite G]

omit [Finite I] in
lemma Tight.two (t : Tight u F) (m : Meets u F X) (b : j ∈ Big X) :
    2 ≤ (X j).ncard := by
  have := (ncard_pos (by toFinite_tac)).mpr (t.nonempty m j)
  change (X j).ncard ≠ 1 at b
  omega

lemma Tight.exclude (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (f : Feasible X) (m : Meets u F X) (r : q ∈ Reach u F (offer X (Big X)) p)
    (b : j ∈ Big X) (c : Enough u F j h)
    (d : h + 2 ≤ (X p).ncard + (X j).ncard) (w : z ∈ X j) :
    u q {z} < u q (F q) := by
  have a : {z} ⊂ X j := ⟨singleton_subset_iff.mpr w,fun e ↦ by
    have y := ncard_le_ncard e
    rw [ncard_singleton] at y
    exact (t.two m b).not_gt (Nat.lt_succ_of_le y)⟩
  apply lt_of_not_ge
  intro v
  have g := (t.path hu f m r b c a v).2
  rw [ncard_singleton] at g
  omega

lemma Tight.short (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (f : Feasible Y) (m : Meets u F Y) (b : q ∈ Big Y)
    (c : ∀ j ∈ Big Y, Enough u F j ((Y q).ncard + (Y j).ncard - 2)) :
    Short u F q := by
  let S := Reach u F (offer Y (Big Y)) q
  refine ⟨S,Y,root_mem _ _ _ _,m,?_⟩
  intro i r z a
  obtain ⟨l,w⟩ := (t.full _ f m).2 z
  have n : l ∉ Big Y := by
    intro g
    have := t.two m b
    exact (t.exclude hu f m r g (c _ g) (by omega) w).not_ge a
  obtain ⟨x,e⟩ := ncard_eq_one.mp (show (Y l).ncard = 1 from by_contradiction n)
  have eq : Y l = {z} := by simp [e,show z = x by simpa [e] using w]
  exact ⟨l,closed_reach _ _ _ _ i r l (by rw [offer_eq Y n,eq]; exact a),
    fun d ↦ n (d.symm ▸ b),eq⟩

end FairMany.Ceiling
