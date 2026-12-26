module

public import LeanSmallProblems.FairFrontierPanel
public import LeanSmallProblems.FairReach

/-! A floor profile requiring all goods. The number of goods sufficient
for a particular floor bounds every possible chain of exchanges ending
inside the corresponding bundle. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j p q : I} {A B : Set G} {h : ℕ}

structure Tight (u : I → Set G → R) (F : I → Set G) : Prop where
  feasible : Front.attainable u F
  positive : ∀ i, u i ∅ < u i (F i)
  full : ∀ X, Feasible X → Meets u F X → Partitioned X

/-- A bundle can be set aside without underpaying anyone else. -/
def Available (u : I → Set G → R) (F : I → Set G) (i : I) (A : Set G) : Prop :=
  ∃ X, Feasible X ∧ A ⊆ X i ∧ ∀ l, l ≠ i → u l (F l) ≤ u l (X l)

lemma Available.sub (a : Available u F i A) (s : B ⊆ A) : Available u F i B := by
  obtain ⟨X,x,t,r⟩ := a
  exact ⟨X,x,s.trans t,r⟩

lemma Available.lower (a : Available u X i A) (m : Meets u F X) : Available u F i A := by
  obtain ⟨Y,y,t,r⟩ := a
  exact ⟨Y,y,t,fun l n ↦ (m l).trans (r l n)⟩

def Enough (u : I → Set G → R) (F : I → Set G) (i : I) (h : ℕ) : Prop :=
  ∀ A : Set G, A.ncard = h → Available u F i A → u i (F i) ≤ u i A

lemma Tight.nonempty (t : Tight u F) (m : Meets u F X) (i : I) : (X i).Nonempty := by
  by_contra! e
  exact (t.positive i).not_ge (e ▸ m i : u i (F i) ≤ u i ∅)

/-- Divide the stock of two agents as desired. -/
lemma split_stock (f : Feasible X) (e : i ≠ j) (a : A ⊆ X i ∪ X j) :
    ∃ Y, Feasible Y ∧ Y i = A ∧ Y j = (X i ∪ X j) \ A ∧
      ∀ l, l ≠ i → l ≠ j → Y l = X l := by
  classical
  let W l := if l = i then A else if l = j then (X i ∪ X j) \ A else X l
  have off (l x) (hi : l ≠ i) (hj : l ≠ j) (v : x ∈ X l) (b : x ∈ X i ∪ X j) : False :=
    b.elim (fun w ↦ hi (f v w)) (fun w ↦ hj (f v w))
  refine ⟨W,?_,by simp [W],by simp [W,e.symm],fun l r s ↦ by simp [W,r,s]⟩
  intro l r x v w
  unfold W at v w
  split_ifs at v w
  all_goals first | exact f v w | solve | grind

variable [Finite G]

omit [Finite G] in
lemma Enough.le (c : Enough u F i h) (hu : ∀ i, StrictMono (u i))
    (a : Available u F i A) (z : h ≤ A.ncard) : u i (F i) ≤ u i A := by
  obtain ⟨B,s,d⟩ := exists_subset_card_eq z
  exact (c B d (a.sub s)).trans ((hu i).monotone s)

lemma Tight.minimal (t : Tight u F) (f : Feasible X) (m : Meets u F X)
    (s : A ⊆ X i) (v : u i (F i) ≤ u i A) : X i = A := by
  apply Subset.antisymm _ s
  by_contra d
  obtain ⟨W,⟨w,b,g⟩,y⟩ := reflow_trim (u := u) (b := 1) f s (ncard_lt_ncard ⟨s,d⟩)
  have e := t.full W w (by
    intro l
    by_cases r : l = i
    · rwa [r,y]
    exact (m l).trans (g l r))
  obtain ⟨x,z⟩ := (ncard_pos (by toFinite_tac)).mp b
  obtain ⟨j,hj⟩ := e.2 x
  exact z j hj

lemma Tight.bound (t : Tight u F) (f : Feasible X) (m : Meets u F X)
    (c : Enough u F i h) : (X i).ncard ≤ h := by
  by_contra! b
  obtain ⟨A,s,d⟩ := exists_subset_card_eq b.le
  exact b.ne ((t.minimal f m s (c _ d ⟨X,f,s,fun l _ ↦ m l⟩)) ▸ d.symm : h = (X i).ncard)

/-- Only the recipient q may be below the floor before the exchange.
The inequality counts even the goods that the donor keeps. -/
lemma Tight.cost (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (f : Feasible X) (m : ∀ l, l ≠ q → u l (F l) ≤ u l (X l))
    (c : Enough u F j h) (e : q ≠ j) (a : A ⊆ X j) (v : u q (F q) ≤ u q A) :
    (X q).ncard + (X j).ncard ≤ A.ncard + h := by
  obtain ⟨W,w,l,r,o⟩ := split_stock f e (a.trans subset_union_right)
  have d := ncard_sdiff_add_ncard_of_subset (a.trans (subset_union_right (s := X q) (t := X j)))
  rw [← r,ncard_union_eq (disjoint_left.mpr fun _ x y ↦ e (f x y))] at d
  by_contra! z
  have avail : Available u F j (W j) := by
    refine ⟨W,w,Subset.rfl,?_⟩
    intro i k
    by_cases b : i = q
    · rwa [b,l]
    rw [o i b k]
    exact m i b
  have g : Meets u F W := by
    intro i
    by_cases b : i = q
    · rwa [b,l]
    by_cases k : i = j
    · rw [k]
      exact c.le hu avail (by omega)
    rw [o i b k]
    exact m i b
  have := t.bound w g c
  omega

/-- In a chain we may withhold any chosen set of bundles. -/
noncomputable def offer (X : I → Set G) (D : Set I) (i : I) : Set G := by
  classical
  exact if i ∈ D then ∅ else X i

omit [Finite G] in
lemma offer_eq {D : Set I} (X : I → Set G) (e : i ∉ D) : offer X D i = X i := by
  simp [offer,e]

variable [Finite I] {D : Set I}

omit [Finite G] in
lemma shift (pos : ∀ i, u i ∅ < u i (F i)) (f : Feasible X) (m : Meets u F X)
    (r : q ∈ Reach u F (offer X D) p) :
    ∃ Y, Feasible Y ∧ Y q = X p ∧ (∀ l, l ≠ q → u l (F l) ≤ u l (Y l)) ∧
      (∀ l ∉ D, l ≠ q → ∃ a ∉ D, a ≠ p ∧ Y l = X a) ∧
      ∀ l ∈ D, p ≠ l → l ≠ q ∧ Y l = X l := by
  obtain ⟨g,b,e,s⟩ := move r
  have step (l) (d : l ≠ q) : l = g l ∨ (g l ∉ D ∧ u l (F l) ≤ u l (X (g l))) := by
    rcases s l d with a | v
    · exact .inl a
    by_cases h : g l ∈ D
    · rw [show offer X D (g l) = ∅ by simp [offer,h]] at v
      exact False.elim ((pos l).not_ge v)
    rw [offer_eq X h] at v
    exact .inr ⟨h,v⟩
  refine ⟨X ∘ g,fun _ _ _ x y ↦ b (f x y),congrArg X e,?_,?_,?_⟩
  · intro l d
    rcases step l d with a | v
    · simpa only [comp_apply,← a] using m l
    exact v.2
  · intro l v d
    refine ⟨g l,?_,fun a ↦ d (b (a.trans e.symm)),rfl⟩
    rcases step l d with a | t
    · rwa [← a]
    exact t.1
  intro l d n
  obtain ⟨z,c⟩ := Finite.surjective_of_injective b l
  have a : z ≠ q := fun h ↦ n (e.symm.trans ((congrArg g h.symm).trans c))
  have v : z = l := ((step z a).resolve_right (fun h ↦ h.1 (c.symm ▸ d))).trans c
  subst z
  exact ⟨a,congrArg X c⟩

lemma Tight.path (t : Tight u F) (hu : ∀ i, StrictMono (u i))
    (f : Feasible X) (m : Meets u F X) (r : q ∈ Reach u F (offer X D) p)
    (d : j ∈ D) (c : Enough u F j h) (a : A ⊂ X j) (v : u q (F q) ≤ u q A) :
    p ≠ j ∧ (X p).ncard + (X j).ncard ≤ A.ncard + h := by
  obtain ⟨Y,y,e,g,_,b⟩ := shift t.positive f m r
  have n : p ≠ j := by
    rintro rfl
    have z : Meets u F Y := by
      intro i
      by_cases w : i = q
      · rw [w,e]
        exact v.trans ((hu q).monotone a.1)
      exact g i w
    rw [← e] at a
    exact a.2 (t.minimal y z a.1 v).subset
  obtain ⟨k,l⟩ := b j d n
  exact ⟨n,by rw [← e,← l]; exact t.cost hu y g c k.symm (l.symm ▸ a.1) v⟩

end FairMany.Ceiling
