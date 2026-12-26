module

public import LeanSmallProblems.FairFrontierPanel

/-! On each two-coordinate projection there are adjacent utility pairs
where the failing owner changes. Other participants are free to trade
and only need their common floors. No interpolation of utilities. -/
@[expose] public section
namespace FairMany.Front
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {K r : I → ℕ} {F X Y W : I → Set G} {i j : I} {S : Set I}

structure Switch (u : I → Set G → R) (K : I → ℕ) (F : I → Set G)
    (i j : I) (X Y : I → Set G) : Prop where
  ne : i ≠ j
  first : Panel u F {i,j} X
  last : Panel u F {i,j} Y
  left : i ∈ failures u K X
  right : j ∈ failures u K Y
  hi : u i (Y i) < u i (X i)
  hj : u j (X j) < u j (Y j)
  corner : ∀ W, Feasible W → Meets u F W →
    u i (Y i) < u i (W i) → u j (W j) ≤ u j (X j)

lemma Switch.flip (h : Switch u K F i j X Y) : Switch u K F j i Y X := by
  refine ⟨h.ne.symm,by rw [pair_comm]; exact h.last,by rw [pair_comm]; exact h.first,
    h.right,h.left,h.hj,h.hi,?_⟩
  intro W w g z
  exact le_of_not_gt fun a ↦ z.not_ge (h.corner W w g a)

lemma Panel.enlarge (h : Panel u F S Y) {T : Set I} (s : S ⊆ T)
    (t : ∀ W, Feasible W → Meets u F W → (∀ i ∈ T, u i (Y i) ≤ u i (W i)) →
      ∀ i ∈ T \ S, u i (W i) ≤ u i (Y i)) : Panel u F T Y := by
  refine ⟨h.part,h.po,h.base,?_⟩
  intro W w g v i e
  by_cases a : i ∈ S
  · exact h.top W w g (fun j b ↦ v j (s b)) i a
  exact t W w g v i ⟨e,a⟩

variable [Finite I] [Finite G]

lemma improve_panel [Nonempty I] (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (m : Meets u F X) (S : Set I) :
    ∃ Y, Panel u F S Y ∧ ∀ i ∈ S, u i (X i) ≤ u i (Y i) := by
  classical
  let H i := if i ∈ S then X i else F i
  have a : Meets u H X := by
    intro i
    unfold H
    split
    · exact le_rfl
    exact m i
  obtain ⟨Y,p⟩ := panel hu ⟨X,x,a⟩ S
  have up (i) (e : i ∈ S) : u i (X i) ≤ u i (Y i) := by simpa [H,e] using p.base i
  have f : Meets u F Y := by
    intro i
    by_cases e : i ∈ S
    · exact (m i).trans (up i e)
    simpa [H,e] using p.base i
  refine ⟨Y,⟨p.part,p.po,f,?_⟩,up⟩
  intro W w g v
  apply p.top W w _ v
  intro i
  unfold H
  split
  · next e => exact (up i e).trans (v i e)
  exact g i

/-- Each chosen first coordinate has a maximum on every larger projection. -/
lemma panel_max [Nonempty I] (hu : ∀ i, StrictMono (u i)) (a : attainable u F)
    (e : i ∈ S) : ∃ Y, Panel u F S Y ∧ Panel u F {i} Y := by
  obtain ⟨X,x⟩ := panel hu a {i}
  obtain ⟨Y,y,h⟩ := improve_panel hu x.part.1 x.base S
  refine ⟨Y,y,y.part,y.po,y.base,?_⟩
  intro W w g v l z
  have t : l ∈ S := mem_singleton_iff.mp z ▸ e
  exact (x.top W w g (fun j d ↦ (h j (mem_singleton_iff.mp d ▸ e)).trans (v j d)) l z).trans
    (h l t)

variable [Nonempty I]

/-- The last i-failure in order of increasing j-utility, followed by
the largest i-utility attainable strictly beyond that cut. -/
theorem switch (hu : ∀ i, StrictMono (u i)) (a : attainable u F)
    (h : RecoverAt u K r F) (pos : ∀ i, 0 < r i)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (n : i ≠ j) :
    ∃ X Y, Switch u K F i j X Y ∧ failures u K Y = {j} ∧
      ∀ Z, Panel u F {i,j} Z → u j (X j) < u j (Z j) → failures u K Z = {j} := by
  classical
  let T := ({i,j} : Set I)
  have ei : i ∈ T := by simp [T]
  have ej : j ∈ T := by simp [T]
  obtain ⟨A,ap,aa⟩ := panel_max hu a ei
  let L := {X | Panel u F T X ∧ i ∈ failures u K X}
  obtain ⟨X,⟨x,bad⟩,mx⟩ := Set.Finite.exists_maximalFor (fun Z ↦ u j (Z j)) L
    (by toFinite_tac) ⟨A,ap,by rw [aa.unique hu h pos no]; exact rfl⟩
  have after (Z) (p : Panel u F T Z) (z : u j (X j) < u j (Z j)) :
      failures u K Z = {j} := by
    have e : i ∉ failures u K Z := fun b ↦ z.not_ge (mx (j := Z) ⟨p,b⟩ z.le)
    have s := p.individual hu ⟨i,ei⟩ h pos
    have r : failures u K Z ⊆ {j} := fun l v ↦ (mem_insert_iff.mp (s v)).resolve_left
      (fun q ↦ e (q ▸ v))
    obtain ⟨q,d⟩ := not_forall.mp
      (show ¬ BudgetEF K u Z from fun z ↦ no ⟨Z,p.part,p.po,z⟩)
    exact r.antisymm (singleton_subset_iff.mpr (mem_singleton_iff.mp (r d) ▸ d))
  obtain ⟨W,⟨w,c,g⟩,v⟩ := h X x.part x.po x.base i bad
  have m : Meets u F W := by
    intro l
    by_cases e : l = i
    · rwa [e]
    exact (x.base l).trans (g l e)
  obtain ⟨U,z,t,q,_⟩ := boost w hu {j} (by rw [ncard_singleton]; exact (pos i).trans_le c)
  have hi := (g j n.symm).trans_lt (q j rfl)
  let D := {Z | Feasible Z ∧ Meets u F Z ∧ u j (X j) < u j (Z j)}
  obtain ⟨B,⟨b,r,k⟩,best⟩ := Set.Finite.exists_maximalFor (fun Z ↦ u i (Z i)) D
    (by toFinite_tac) ⟨U,z,fun l ↦ (m l).trans (t l),hi⟩
  obtain ⟨Y,y,d⟩ := improve_panel hu b r T
  have up := k.trans_le (d j ej)
  have right := after Y y up
  have low : u i (Y i) < u i (X i) := by
    by_contra! high
    apply up.not_ge
    apply x.top Y y.part.1 y.base _ j ej
    intro l p
    rcases mem_insert_iff.mp p with e|e
    · rwa [e]
    rw [mem_singleton_iff.mp e]
    exact up.le
  refine ⟨X,Y,⟨n,x,y,bad,by rw [right]; exact rfl,low,up,?_⟩,right,after⟩
  intro V f pay gain
  exact le_of_not_gt fun l ↦ gain.not_ge ((best (j := V) ⟨f,pay,l⟩
    ((d i ei).trans gain.le)).trans (d i ei))

end FairMany.Front
