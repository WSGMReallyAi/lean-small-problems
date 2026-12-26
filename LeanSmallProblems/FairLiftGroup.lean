module

public import LeanSmallProblems.FairLadderRows

/-! Which simultaneous strict improvements can a single reallocation
unlock? Each selected owner is exchangeable with *every* blocked
coordinate. The same partial assignment works before deciding which
coordinate will get the spare good. -/
@[expose] public section
namespace FairMany.Raise
open Set Growing Front Ladder

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {i j l : I}
  {F W X Y : I → Set G} {E : Policy I G} {b : Stock I G} {S T : Set I}

def Block (u : I → Set G → R) (F : I → Set G) (T : Set I) :=
  {i | ¬ supports u F (insert i T)}

def high (u : I → Set G → R) (F X : I → Set G) :=
  {i | u i (F i) < u i (X i)}

lemma smaller (a : supports u F T) (d : S ⊆ T) : supports u F S := by
  obtain ⟨X,x,g,h⟩ := a
  exact ⟨X,x,g,fun i e ↦ h i (d e)⟩

lemma realized (x : Feasible X) (g : Meets u F X) : supports u F (high u F X) :=
  ⟨X,x,g,fun _ e ↦ e⟩

lemma block_mono (d : S ⊆ T) : Block u F S ⊆ Block u F T :=
  fun _ h a ↦ h (smaller a (insert_subset_insert d))

lemma block_off (a : supports u F T) (e : i ∈ Block u F T) : i ∉ T :=
  fun t ↦ e (smaller a (insert_subset t Subset.rfl))

lemma block_exact (e : i ∈ Block u F T) (x : Feasible X)
    (m : Meets u F X) (h : Improves u F X T) : u i (X i) = u i (F i) := by
  refine le_antisymm (le_of_not_gt fun z ↦ e ⟨X,x,m,?_⟩) (m i)
  rintro l (rfl|t)
  · exact z
  exact h _ t

/-- The obstruction also applies if one makes an extra coordinate
strict with a spare item. -/
lemma block_spent [Finite G] [Finite I] (hu : ∀ i, StrictMono (u i)) (e : i ∈ Block u F T)
    (x : Feasible X) (m : Meets u F X) (h : Improves u F X T) : Free X = ∅ := by
  by_contra! n
  obtain ⟨Y,y,r,t,_⟩ := boost x hu {i} (by
    rw [ncard_singleton]
    exact (ncard_pos (by toFinite_tac)).mpr n)
  apply e
  refine ⟨Y,y,fun l ↦ (m l).trans (r l),?_⟩
  rintro l (rfl|a)
  · exact (m l).trans_lt (t l rfl)
  exact (h l a).trans_le (r l)

variable [Finite G] [Finite I]

lemma add (hu : ∀ i, StrictMono (u i)) (x : Feasible X) (m : Meets u F X)
    (h : Improves u F X T) (z : 0 < (Free X).ncard) (i : I) :
    supports u F (insert i T) := by
  obtain ⟨Y,y,g,v,_⟩ := boost x hu {i} (by rwa [ncard_singleton])
  refine ⟨Y,y,fun j ↦ (m j).trans (g j),?_⟩
  rintro l (rfl|a)
  · exact (m l).trans_lt (v l rfl)
  exact (h l a).trans_le (g l)

lemma spend (hu : ∀ i, StrictMono (u i)) (e : i ∈ Block u F T)
    (w : Feasible W) (m : Meets u F W) (h : Improves u F W (T \ {j}))
    (s : 0 < (Free W).ncard) :
    j ∈ T ∧ u j (W j) = u j (F j) ∧ (Free W).ncard = 1 ∧ u i (W i) = u i (F i) := by
  have n : ¬ Improves u F W T := fun v ↦ e (add hu w m v s i)
  have p : j ∈ T := by_contradiction fun z ↦ n fun l a ↦ h l ⟨a,by
    rintro rfl
    exact z a⟩
  have c : u j (W j) = u j (F j) := by
    refine le_antisymm (le_of_not_gt fun b ↦ n ?_) (m j)
    intro l a
    by_cases g : l = j
    · rwa [g]
    exact h l ⟨a,g⟩
  have full (Y : I → Set G) (v : Meets u W Y)
      (t : u j (W j) < u j (Y j)) : Improves u F Y T := by
    intro l a
    by_cases g : l = j
    · rw [g]; exact (m j).trans_lt t
    exact (h l ⟨a,g⟩).trans_le (v l)
  have length : (Free W).ncard = 1 := by
    apply le_antisymm _ s
    by_contra! d
    obtain ⟨Y,y,v,g,r⟩ := boost_reserve (S := {j}) (b := 1) hu w (by
      rw [ncard_singleton]; omega)
    exact e (add hu y (fun l ↦ (m l).trans (v l)) (full Y v (g j rfl)) r i)
  obtain ⟨Y,y,v,g,_⟩ := boost w hu {j} (by rwa [ncard_singleton])
  have q := block_exact e y (fun l ↦ (m l).trans (v l)) (full Y v (g j rfl))
  exact ⟨p,c,length,le_antisymm ((v i).trans q.le) (m i)⟩

end FairMany.Raise
