module

public import LeanSmallProblems.FairDemandTable

/-! Compress deletion witnesses to one minimum set per coalition. -/
@[expose] public section
namespace FairMany.Deletion
open Set Reserve
variable {I G R : Type*} [LinearOrder R] {p : Table I} {X : I → Set G}
  {u : I → Set G → R}

abbrev Masks (I G : Type*) := I → Set I → Set G

def covered (K : Masks I G) (j : I) (D : Set G) : Set I :=
  {i | ∃ S, i ∈ S ∧ K j S ⊆ D}

structure Fits (p : Table I) (X : I → Set G) (K : Masks I G) : Prop where
  sub : ∀ j S, K j S ⊆ X j
  size : ∀ j S, (K j S).ncard = p j S
  cost : ∀ j D, D ⊆ X j → p j (covered K j D) ≤ D.ncard
  empty : ∀ i, X i = ∅ → ∀ j S, i ∈ S → X j ⊆ K j S

variable {K : Masks I G}

theorem Records.fits (r : Records p u X) (m : ∀ i, StrictMono (u i)) :
    ∃ K, Fits p X K := by
  choose K sub size ok using fun j S ↦ (r j S _).mpr le_rfl
  refine ⟨K,sub,fun j S ↦ le_antisymm (size j S) ?_,fun j D d ↦ ?_,?_⟩
  · exact (r j S _).mp ⟨_,sub j S,le_rfl,ok j S⟩
  · refine (r j _ _).mp ⟨D,d,le_rfl,?_⟩
    rintro i ⟨S,a,s⟩
    exact ((m i).monotone (sdiff_subset_sdiff_right s)).trans (ok j S i a)
  intro i e j S a x b
  by_contra h
  have lt : X i ⊂ X j \ K j S := by
    rw [e]
    exact ⟨empty_subset _,fun sub ↦ sub (show x ∈ X j \ K j S from ⟨b,h⟩)⟩
  exact (m i lt).not_ge (ok j S i a)

def Safe (X : I → Set G) (K : Masks I G) (i : I) (A : Set G) :=
  ∀ j, i ∈ covered K j (X j \ A)

lemma Safe.down {i : I} {A B : Set G} (h : Safe X K i B) (s : A ⊆ B) :
    Safe X K i A := by
  intro j
  obtain ⟨S,a,t⟩ := h j
  exact ⟨S,a,t.trans (sdiff_subset_sdiff_right s)⟩

open Classical in
noncomputable def grade (X : I → Set G) (K : Masks I G) (i : I) (A : Set G) :=
  if Safe X K i A then if X i ⊆ A then 1 else 0 else (2 : ℕ)

lemma grade_mono (X : I → Set G) (K : Masks I G) (i : I) : Monotone (grade X K i) := by
  intro A B s
  unfold grade
  split_ifs <;> first | decide | grind [Safe.down, Set.Subset.trans]


lemma Fits.remote (f : Fits p X K) (x : Feasible X) {j l i : I} {B : Set G}
    (s : B ⊆ X j) (ne : l ≠ j) : i ∈ covered K l (X l \ B) :=
  ⟨{i},rfl,fun _ b ↦ ⟨f.sub _ _ b,fun a ↦ ne (x (f.sub _ _ b) (s a))⟩⟩

variable [Finite G]

lemma Fits.free (f : Fits p X K) {i j : I} (e : p j {i} = 0) (B : Set G) :
    i ∈ covered K j (X j \ B) := by
  have z := (ncard_eq_zero (toFinite _)).mp ((f.size j {i}).trans e)
  exact ⟨{i},rfl,by rw [z]; exact empty_subset _⟩

lemma Fits.own (f : Fits p X K) (v : Valid p) (x : Feasible X) (i : I) :
    grade X K i (X i) = 1 := by
  have a : Safe X K i (X i) := by
    intro j
    by_cases t : j = i
    · subst j; exact f.free (v.rows i).own _
    exact f.remote x Subset.rfl t
  simp [grade,a]

lemma Fits.accept (f : Fits p X K) (v : Valid p) (x : Feasible X)
    {B : Set G} {j i : I} (s : B ⊆ X j) :
    value (grade X K) i B ≤ value (grade X K) i (X i) ↔ Safe X K i B := by
  constructor
  · intro e
    by_contra h
    exact (gain (v := grade X K) (i := i) (B := X i) (D := B)
      (by rw [f.own v x]; simp [grade,h])).not_ge e
  intro a
  by_cases t : X i ⊆ B
  · suffices b : B ⊆ X i from (strict (grade_mono X K i)).monotone b
    by_cases e : i = j
    · subst j; exact s
    have z : X i = ∅ := eq_empty_of_forall_notMem fun _ h ↦ e (x h (s (t h)))
    obtain ⟨S,b,h⟩ := a j
    exact fun _ w ↦ False.elim ((h (f.empty i z j S b (s w))).2 w)
  exact (gain (v := grade X K) (i := i) (B := B) (D := X i)
    (by rw [f.own v x]; simp [grade,a,t])).le

lemma Fits.records (f : Fits p X K) (v : Valid p) (x : Feasible X) :
    Records p (value (grade X K)) X := by
  intro j S l
  constructor
  · rintro ⟨D,d,b,t⟩
    have sub : S ⊆ covered K j D := by
      intro i a
      obtain ⟨T,h,r⟩ := (f.accept v x sdiff_subset).mp (t i a) j
      exact ⟨T,h,fun y z ↦ by
        have w := r z
        by_contra n
        exact w.2 ⟨w.1,n⟩⟩
    exact ((v.rows j).mono sub).trans ((f.cost j D d).trans b)
  intro b
  refine ⟨_,f.sub j S,(f.size j S).trans_le b,fun i a ↦ (f.accept v x sdiff_subset).mpr ?_⟩
  intro l
  by_cases e : l = j
  · subst l
    exact ⟨S,a,fun _ h ↦ ⟨f.sub j S h,fun n ↦ n.2 h⟩⟩
  exact f.remote x sdiff_subset e

end FairMany.Deletion
