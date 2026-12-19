module

public import LeanSmallProblems.FairChainCut

/-! Comparing different failed rows by actually returning packages to
other agents, including when a third agent is involved. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F Y : I → Set G} {k b s : ℕ} {i q : I} {A C : Set G}

omit [Finite I] in
lemma OwnerRow.pieces (row : OwnerRow u k F i 1 Y) (sub : A ⊂ Y i) :
    u i A ≤ u i (F i) := by
  obtain ⟨W,h,e⟩ := reflow_trim (u := u) (b := 1) row.part.1 sub.1
    (ncard_lt_ncard sub)
  exact e ▸ row.limit W h

omit [Finite I] in
lemma OwnerRow.pays (row : OwnerRow u k F i 1 Y) (hu : ∀ l, StrictMono (u l))
    {p : ℕ} (test : Quota (u i) k p) (v : u i (F i) ≤ u i C) :
    p < C.ncard :=
  test.forces (hu i) (fail_large hu row.bad) (fun _ a ↦ (row.pieces a).trans v)

omit [Finite I] [Finite G] in
/-- Move i to a benchmark package that touches at most one other
holder q. Leave q to be satisfied out of the remaining part of Y i. -/
lemma direct_vacancy (hy : Feasible Y) (ne : i ≠ q)
    (high : u i (F i) ≤ u i C) (loc : C ⊆ Y i ∪ Y q) : Vacancy u F Y i q C := by
  classical
  let X l := if l = i then C else if l = q then ∅ else Y l
  have rest (l) (e : l ≠ i) : X l ⊆ Y l := by simp [X,e]; split <;> simp
  have root (l) (e : l ≠ i) : Disjoint (X l) C := by
    by_cases t : l = q
    · simp [X,ne.symm,t]
    exact disjoint_left.mpr fun _ a b ↦ (loc b).elim
      (fun w ↦ e (hy (rest l e a) w)) (fun w ↦ t (hy (rest l e a) w))
  refine ⟨X,?_,by simp [X,ne.symm],?_,fun l a b ↦ by simp [X,b,a],
    fun _ ↦ by simpa [X] using high⟩
  · intro l m x a b
    by_cases e : l = i <;> by_cases t : m = i
    · exact e.trans t.symm
    · exact False.elim (disjoint_left.mp (root m t) b (by simpa [X,e] using a))
    · exact False.elim (disjoint_left.mp (root l e) a (by simpa [X,t] using b))
    exact hy (rest l e a) (rest m t b)
  rintro x ⟨a,c⟩ l h
  by_cases e : l = i
  · exact c (by simpa [X,e] using h)
  exact e (hy (rest l e h) a)

omit [Finite I] in
/-- If another row pays i with C using only i's and q's goods, then
every sufficiently small residual wanted by q must touch C. -/
theorem OwnerRow.intercept (row : OwnerRow u k F i b Y) (hu : ∀ l, StrictMono (u l))
    (ne : i ≠ q) (high : u i (F i) ≤ u i C) (loc : C ⊆ Y i ∪ Y q)
    (sub : A ⊆ Y i) (want : u q (Y q) ≤ u q A)
    (room : A.ncard + b + (Y i ∩ C).ncard < (Y i).ncard) :
    (A ∩ C).Nonempty := by
  by_contra h
  have inc : A ⊆ Y i \ C := fun x a ↦ ⟨sub a,fun c ↦ h ⟨x,a,c⟩⟩
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y i) C
  exact (row.reject hu (direct_vacancy row.part.1 ne high loc) inc (by omega)).not_ge want

omit [Finite I] in
/-- In particular an agent who demands a residual cannot hold a
package that reaches the owner's floor, even in the presence of ties. -/
theorem OwnerRow.separate (row : OwnerRow u k F i b Y) (hu : ∀ l, StrictMono (u l))
    (sub : A ⊆ Y i) (want : u q (Y q) < u q A)
    (room : A.ncard + b < (Y i).ncard) : u i (Y q) < u i (F i) := by
  have ne : i ≠ q := by rintro rfl; exact want.not_ge ((hu _).monotone sub)
  have dis : Disjoint (Y i) (Y q) := disjoint_left.mpr fun _ a b ↦ ne (row.part.1 a b)
  by_contra! h
  obtain ⟨x,a,c⟩ := row.intercept hu ne h subset_union_right sub want.le
    (by rw [disjoint_iff_inter_eq_empty.mp dis,ncard_empty]; omega)
  exact disjoint_left.mp dis (sub a) c

/-- A simultaneous family, indexed by owners rather than allocations. -/
structure Schedule (u : I → Set G → R) (k : ℕ) (F : I → Set G)
    (Y : I → I → Set G) : Prop where
  row : ∀ i, OwnerRow u k F i 1 (Y i)

theorem schedule_exists [Nonempty I] (hu : ∀ l, StrictMono (u l))
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F Y, Schedule u k F Y := by
  obtain ⟨F,_,rows⟩ := reflow_rows (r := fun _ ↦ 1) hu (by simp) (by simp) no
  choose Y h using rows
  exact ⟨F,Y,⟨h⟩⟩

variable {M : I → I → Set G}

omit [Finite I] in
/-- A whole cycle of changes can be inspected by applying this
comparison to each directed edge. The challenger changes across sets. -/
theorem Schedule.challenge (h : Schedule u k F M) (hu : ∀ l, StrictMono (u l))
    (hk : 2 ≤ k) (size : (M i i).ncard = k + s) (sub : A ⊆ M i i) (cnt : A.ncard = s) :
    ∃ q, i ≠ q ∧ u q (M i q) < u q A ∧
      (∀ D, D ⊂ M q q → u q D ≤ u q (M i q)) ∧
      (∀ j, u i (M i q) < u i (M j i)) ∧
      ∀ j, M j i ⊆ M i i ∪ M i q → (M i i ∩ M j i).ncard + 1 < k →
        (A ∩ M j i).Nonempty := by
  have bad := threat (fun l ↦ le_refl (u l (M i l))) (h.row i).bad size sub cnt.ge
  unfold Safe at bad
  push Not at bad
  obtain ⟨q,w⟩ := bad
  have ne : i ≠ q := by rintro rfl; exact w.not_ge ((hu _).monotone sub)
  have t := (h.row i).separate hu sub w (by omega)
  exact ⟨q,ne,w,fun D d ↦ ((h.row q).pieces d).trans ((h.row i).base q),
    fun j ↦ t.trans_le ((h.row j).base i),
    fun j loc room ↦ (h.row i).intercept hu ne ((h.row j).base i) loc sub w.le (by omega)⟩

end FairMany.Growing
