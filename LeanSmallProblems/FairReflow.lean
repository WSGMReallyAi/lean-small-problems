module

public import LeanSmallProblems.FairOwnerPacking

/-! Floors measured after reallocating an arbitrary number of packages.
A separate reserve requirement is allowed for each possible owner. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {k : ℕ} {K r : I → ℕ} {F Y W : I → Set G} {i : I}

/-- Only the designated owner can drop in value. -/
def Reflow (u : I → Set G → R) (Y : I → Set G) (i : I) (b : ℕ) (W : I → Set G) :=
  Feasible W ∧ b ≤ (Free W).ncard ∧ ∀ l, l ≠ i → u l (Y l) ≤ u l (W l)

/-- The budget belongs to the target, and is shared by all observers. -/
def BudgetEF (K : I → ℕ) (u : I → Set G → R) (Y : I → Set G) :=
  ∀ i, ∃ D ⊆ Y i, D.ncard ≤ K i ∧ Safe u Y (Y i \ D)

def RecoverAt (u : I → Set G → R) (K r : I → ℕ) (F : I → Set G) :=
  ∀ Y, Partitioned Y → Efficient u Y → Meets u F Y →
    ∀ i, Fails u Y (K i) (Y i) → ∃ W, Reflow u Y i (r i) W ∧ u i (F i) ≤ u i (W i)

def Recoverable (u : I → Set G → R) (k : ℕ) (r : I → ℕ) (F : I → Set G) :=
  RecoverAt u (fun _ ↦ k) r F

structure OwnerRow (u : I → Set G → R) (k : ℕ) (F : I → Set G)
    (i : I) (b : ℕ) (Y : I → Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  base : Meets u F Y
  bad : Fails u Y k (Y i)
  limit : ∀ W, Reflow u Y i b W → u i (W i) ≤ u i (F i)

omit [Finite I] [Nonempty I] in
lemma reflow_trim {D : Set G} (hy : Feasible Y) (sub : D ⊆ Y i)
    {b : ℕ} (size : D.ncard + b ≤ (Y i).ncard) :
    ∃ W, Reflow u Y i b W ∧ W i = D := by
  classical
  let X l := if l = i then D else Y l
  have inc (l) : X l ⊆ Y l := by
    by_cases e : l = i
    · subst l; simpa [X] using sub
    simp [X,e]
  have hx : Feasible X := fun _ _ _ a b ↦ hy (inc _ a) (inc _ b)
  have spare : Y i \ D ⊆ Free X := by
    rintro x ⟨p,n⟩ l h
    have e := hy (inc l h) p
    exact n (by simpa [X,e] using h)
  have := ncard_le_ncard spare
  have := ncard_sdiff_add_ncard_of_subset sub
  exact ⟨X,⟨hx,by omega,fun l e ↦ by simp [X,e]⟩,by simp [X]⟩

lemma RecoverAt.raise (hu : ∀ i, StrictMono (u i)) (pos : ∀ i, 0 < r i)
    (h : RecoverAt u K r F) (yes : ∃ W, Feasible W ∧ Meets u F W)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (i : I) :
    ∃ X, Feasible X ∧ Meets u F X ∧ u i (F i) < u i (X i) := by
  obtain ⟨W,hw,v⟩ := yes
  obtain ⟨Y,hy,full,po,g⟩ := extend hu hw
  have base : Meets u F Y := fun l ↦ (v l).trans (g l)
  obtain ⟨j,bad⟩ := not_forall.mp (show ¬ BudgetEF K u Y from
    fun fair ↦ no ⟨Y,⟨hy,full⟩,po,fair⟩)
  obtain ⟨Z,⟨hz,c,w⟩,z⟩ := h Y ⟨hy,full⟩ po base j bad
  have val : Meets u F Z := by
    intro l
    by_cases e : l = j
    · rwa [e]
    exact (base l).trans (w l e)
  obtain ⟨X,hx,a,b,_⟩ := boost hz hu {i} (by
    rw [ncard_singleton]; exact (pos j).trans_le c)
  exact ⟨X,hx,fun l ↦ (val l).trans (a l),(val i).trans_lt (b i rfl)⟩

/-- For each i the best attainable value while preserving the other
members of row i and leaving r(i) goods unused is exactly the common
floor for i. All rows simultaneously meet all these floors. -/
theorem reflow_at (hu : ∀ i, StrictMono (u i)) (pos : ∀ i, 0 < r i)
    (cap : ∀ i, r i ≤ K i + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ F, RecoverAt u K r F ∧ ∀ i, ∃ Y, OwnerRow u (K i) F i (r i) Y := by
  classical
  let val (F : I → Set G) i := u i (F i)
  let S := {F | RecoverAt u K r F ∧ ∃ W, Feasible W ∧ Meets u F W}
  have init : (fun _ ↦ ∅) ∈ S := by
    refine ⟨?_,_,show Feasible (fun _ : I ↦ (∅ : Set G)) by simp [Feasible],fun _ ↦ le_rfl⟩
    intro Y hy _ _ j bad
    obtain ⟨W,hw,e⟩ := reflow_trim (u := u) (b := r j) hy.1 (empty_subset (Y j))
      (by rw [ncard_empty,zero_add]; exact (cap j).trans (fail_large hu bad))
    exact ⟨W,hw,by rw [e]⟩
  obtain ⟨F,⟨ref,yes⟩,mx⟩ := Set.Finite.exists_maximalFor val S (by toFinite_tac) ⟨_,init⟩
  refine ⟨F,ref,fun i ↦ ?_⟩
  obtain ⟨X,hx,w,g⟩ := RecoverAt.raise hu pos ref yes no i
  obtain ⟨A,h,minimal⟩ := Set.Finite.exists_minimalFor (u i)
    {A | u i (F i) < u i A} (by toFinite_tac) ⟨X i,g⟩
  change u i (F i) < u i A at h
  have least (B) (b : u i (F i) < u i B) : u i A ≤ u i B :=
    le_of_not_gt fun a ↦ a.not_ge (minimal b a.le)
  let H l := if l = i then A else F l
  have inc : val F ≤ val H := by
    intro l; by_cases e : l = i
    · subst l; simpa [H,val] using h.le
    simp [H,val,e]
  have att : Meets u H X := by
    intro l; by_cases e : l = i
    · subst l; simpa [H] using least _ g
    simpa [H,e] using w l
  have fail : ¬ RecoverAt u K r H := by
    intro p
    have z := mx (j := H) ⟨p,X,hx,att⟩ inc i
    exact h.not_ge (by simpa [H,val] using z)
  unfold RecoverAt at fail
  push Not at fail
  obtain ⟨Y,hy,po,v,j,bad,strict⟩ := fail
  have base : Meets u F Y := fun l ↦ (inc l).trans (v l)
  obtain ⟨Z,hz,p⟩ := ref Y hy po base j bad
  have e : j = i := by
    by_contra z
    exact (strict Z hz).not_ge (by simpa [H,z] using p)
  subst j
  exact ⟨Y,hy,po,base,bad,fun B b ↦ le_of_not_gt fun y ↦
    (strict B b).not_ge (by simpa [H] using least _ y)⟩

lemma Recoverable.raise (hu : ∀ i, StrictMono (u i)) (pos : ∀ i, 0 < r i)
    (h : Recoverable u k r F) (yes : ∃ W, Feasible W ∧ Meets u F W)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (i : I) :
    ∃ X, Feasible X ∧ Meets u F X ∧ u i (F i) < u i (X i) :=
  RecoverAt.raise (K := fun _ ↦ k) hu pos h yes no i

theorem reflow_rows (hu : ∀ i, StrictMono (u i)) (pos : ∀ i, 0 < r i)
    (cap : ∀ i, r i ≤ k + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F, Recoverable u k r F ∧ ∀ i, ∃ Y, OwnerRow u k F i (r i) Y :=
  reflow_at (K := fun _ ↦ k) hu pos cap no

end FairMany.Growing
