module

public import LeanSmallProblems.FairReflow

/-! Moving an uncovered position in an owner row. The first step may
use another row's package at the common floor. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F Y W : I → Set G} {k b s : ℕ} {i q : I} {A : Set G}

omit [Finite I] in
/-- With an extra unit of slack, even a tie at the floor is impossible. -/
theorem OwnerRow.strict (row : OwnerRow u k F i b Y) (hu : ∀ i, StrictMono (u i))
    (hw : Feasible W) (room : b < (Free W).ncard)
    (v : ∀ l, l ≠ i → u l (Y l) ≤ u l (W l)) : u i (W i) < u i (F i) := by
  classical
  obtain ⟨x,f⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.zero_lt_of_lt room)
  let X l := if l = i then insert x (W l) else W l
  have hx : Feasible X := by
    intro l j y a c
    by_cases e : y = x
    · subst y
      have p : l = i := by_contradiction fun h ↦ f l (by simpa [X,h] using a)
      have q : j = i := by_contradiction fun h ↦ f j (by simpa [X,h] using c)
      exact p.trans q.symm
    have inc (j) (z : y ∈ X j) : y ∈ W j := by
      by_cases h : j = i <;> simpa [X,h,e] using z
    exact hw (inc l a) (inc j c)
  have spare : Free W \ {x} ⊆ Free X := by
    rintro y ⟨p,n⟩ l a
    have ne : y ≠ x := n
    apply p l
    by_cases h : l = i <;> simpa [X,h,ne] using a
  have := ncard_le_ncard spare
  have := ncard_sdiff_singleton_of_mem f
  have up := row.limit X ⟨hx,by omega,fun l e ↦ by simpa [X,e] using v l e⟩
  exact lt_of_lt_of_le (hu i (ssubset_insert (f i))) (by simpa [X] using up)

/-- An arbitrary rematching of the other agents using the complement of
the owner's package. Agent q is the only one who still needs a package. -/
def Vacancy (u : I → Set G → R) (F Y : I → Set G) (i q : I) (C : Set G) :=
  ∃ W, Feasible W ∧ W q = ∅ ∧ Y i \ C ⊆ Free W ∧
    (∀ l, l ≠ q → l ≠ i → u l (Y l) ≤ u l (W l)) ∧
    (i ≠ q → u i (F i) ≤ u i (W i))

omit [Finite I] [Finite G] in
lemma Vacancy.fill {C : Set G} (vac : Vacancy u F Y i q C) (sub : A ⊆ Y i \ C)
    (v : u q (Y q) ≤ u q A) (base : Meets u F Y) :
    ∃ X, Feasible X ∧ (Y i \ C) \ A ⊆ Free X ∧
      (∀ l, l ≠ i → u l (Y l) ≤ u l (X l)) ∧ u i (F i) ≤ u i (X i) := by
  classical
  obtain ⟨W,hw,_,spare,g,h⟩ := vac
  let X l := if l = q then A else W l
  have hx : Feasible X := by
    intro l j x a b
    unfold X at a b
    split at a <;> split at b
    · exact ‹l = q›.trans ‹j = q›.symm
    · exact False.elim (spare (sub a) j b)
    · exact False.elim (spare (sub b) l a)
    exact hw a b
  refine ⟨X,hx,?_,?_,?_⟩
  · rintro x ⟨c,d⟩ l a
    unfold X at a; split at a
    · exact d a
    exact spare c l a
  · intro l e
    by_cases t : l = q
    · subst l; simpa [X] using v
    simpa [X,t] using g l t e
  by_cases e : i = q
  · subst i; simpa [X] using (base q).trans v
  simpa [X,e] using h e


omit [Finite I] in
theorem OwnerRow.reject {C : Set G} (row : OwnerRow u k F i b Y)
    (hu : ∀ i, StrictMono (u i)) (vac : Vacancy u F Y i q C)
    (sub : A ⊆ Y i \ C) (room : A.ncard + b < (Y i \ C).ncard) :
    u q A < u q (Y q) := by
  by_contra! h
  obtain ⟨X,hx,f,v,g⟩ := vac.fill sub h row.base
  have := ncard_le_ncard f
  have := ncard_sdiff_add_ncard_of_subset sub
  exact (row.strict hu hx (by omega) v).not_ge g

/-- At the root compare with the floor. Every other step has to keep
the actual value of the package held in this row. -/
noncomputable def Entry (F Y : I → Set G) (i : I) : I → Set G := by
  classical
  exact fun l ↦ if l = i then F i else Y l

omit [Finite G] in
lemma reachable_vacancy (hy : Feasible Y) (base : Meets u F Y)
    (path : q ∈ Reach u (Entry F Y i) Y i) : Vacancy u F Y i q ∅ := by
  classical
  obtain ⟨f,inj,eq,v⟩ := move path
  let W l := if l = q then ∅ else Y (f l)
  have sub (l) : W l ⊆ Y (f l) := by unfold W; split <;> simp
  have hw : Feasible W := fun _ _ _ a b ↦ inj (hy (sub _ a) (sub _ b))
  have val (l) (e : l ≠ q) : u l (Entry F Y i l) ≤ u l (W l) := by
    rw [show W l = Y (f l) from ite_eq_right e]
    rcases v l e with r|g
    · rw [← r]
      by_cases t : l = i
      · subst l; simpa [Entry] using base i
      simp [Entry,t]
    exact g
  refine ⟨W,hw,by simp [W],?_,fun l e t ↦ by simpa [Entry,t] using val l e,
    fun e ↦ by simpa [Entry] using val i e⟩
  rintro x ⟨a,_⟩ l b
  have t : l = q := inj ((hy (sub l b) a).trans eq.symm)
  simp [W,t] at b

/-- Every reachable agent rejects even pieces far larger than the
residual needed for fairness. All demanders lie outside this closed set. -/
theorem OwnerRow.chain_cut (row : OwnerRow u k F i b Y) (hu : ∀ i, StrictMono (u i))
    (bk : b < k) (size : (Y i).ncard = k + s) :
    let S := Reach u (Entry F Y i) Y i
    (∀ q ∈ S, ∀ A ⊆ Y i, A.ncard + b < k + s → u q A < u q (Y q)) ∧
    (∀ q ∈ S, ∀ j ∉ S, u q (Y j) < u q (Entry F Y i q)) ∧
    ∀ A ⊆ Y i, A.ncard = s → ∃ q ∉ S, u q (Y q) < u q A := by
  let S := Reach u (Entry F Y i) Y i
  have deny (q) (a : q ∈ S) (A) (sub : A ⊆ Y i) (room : A.ncard + b < k + s) :=
    row.reject hu (reachable_vacancy row.part.1 row.base a)
      (show A ⊆ Y i \ ∅ by simpa) (by simpa [size])
  refine ⟨deny,fun q a j h ↦ lt_of_not_ge fun g ↦ h (closed_reach _ _ _ _ q a j g),?_⟩
  intro A sub t
  have bad := threat (fun l ↦ le_refl (u l (Y l))) row.bad size sub t.ge
  unfold Safe at bad
  push Not at bad
  obtain ⟨q,w⟩ := bad
  exact ⟨q,fun a ↦ (deny q a A sub (by omega)).not_ge w.le,w⟩

end FairMany.Growing
