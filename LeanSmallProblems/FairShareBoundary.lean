module

public import LeanSmallProblems.FairShareRealize

/-! Necessity: if at most one private good leaves and all other groups
keep their stocks, the transfer cannot be efficient and EFk. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {R : Set G}

/-- Splice in one or two local offers, leaving all other pairs intact.
The second offer is unnecessary when a = b. -/
lemma splice {S T : Set G} (p : Feasible X) (po : Efficient (market D) X)
    (l : (D a).Offer (fun i ↦ X (a, i)) S)
    (r : b ≠ a → (D b).Offer (fun i ↦ X (b, i)) T)
    (sep : Disjoint S T)
    (closed : ∀ g i x, x ∈ X (g, i) → x ∈ S ∪ T → g = a ∨ g = b) : False := by
  classical
  obtain ⟨L,f,sub,pay,j,better⟩ := l
  have aux : ∃ U : Bool → Set G, b ≠ a → Feasible U ∧ (∀ i, U i ⊆ T) ∧
      ∀ i, (D b).score i (X (b, i)) ≤ (D b).score i (U i) := by
    by_cases e : b = a
    · exact ⟨fun _ ↦ ∅,fun h ↦ False.elim (h e)⟩
    obtain ⟨U,u,v,w,_⟩ := r e
    exact ⟨U,fun _ ↦ ⟨u,v,w⟩⟩
  obtain ⟨U,m⟩ := aux
  let Z (q : I × Bool) := if q.1 = a then L q.2 else if q.1 = b then U q.2 else X q
  have left (i) : Z (a, i) = L i := by simp [Z]
  have right (e : b ≠ a) (i) : Z (b, i) = U i := by simp [Z,e]
  have gain (q) : market D q (X q) ≤ market D q (Z q) := by
    obtain ⟨g,i⟩ := q
    by_cases e : g = a
    · rw [e,left]; exact pay i
    by_cases t : g = b
    · subst g; rw [right e]; exact (m e).2.2 i
    simp [Z,e,t]
  have first {g i j x} (c : x ∈ Z (a, i)) (d : x ∈ Z (g,j)) :
      (a, i) = (g,j) := by
    rw [left] at c
    by_cases e : g = a
    · subst g; rw [left] at d; rw [f c d]
    by_cases t : g = b
    · subst g; rw [right e] at d
      exact False.elim (disjoint_left.mp sep (sub i c) ((m e).2.1 j d))
    have old : x ∈ X (g,j) := by simpa [Z,e,t] using d
    exact False.elim ((closed g j x old (.inl (sub i c))).elim e t)
  have second {g i j x} (ne : b ≠ a) (e : g ≠ a)
      (c : x ∈ Z (b, i)) (d : x ∈ Z (g,j)) : (b, i) = (g,j) := by
    rw [right ne] at c
    by_cases t : g = b
    · subst g; rw [right ne] at d; rw [(m ne).1 c d]
    have old : x ∈ X (g,j) := by simpa [Z,e,t] using d
    exact False.elim ((closed g j x old (.inr ((m ne).2.1 i c))).elim e t)
  have feas : Feasible Z := by
    rintro ⟨g,i⟩ ⟨h,u⟩ x c d
    by_cases e : g = a
    · subst g; exact first c d
    by_cases v : h = a
    · subst h; exact (first d c).symm
    by_cases w : g = b
    · subst g; exact second e v c d
    by_cases t : h = b
    · subst h; exact (second v e d c).symm
    exact p (x := x) (by simpa [Z,e,w] using c) (by simpa [Z,v,t] using d)
  have := po Z feas gain (a,j)
  rw [left] at this
  exact better.not_ge this

variable [Finite G]

lemma can_get (p : Feasible X) (fair : EF k (market D) X) (g : I) :
    (D g).Offer (fun i ↦ X (g, i)) (insert (D g).z (D g).M) := by
  have d (i : Bool) : Disjoint (X (g, i)) (X (g,!i)) :=
    disjoint_left.mpr fun _ x y ↦ by simpa using congrArg Prod.snd (p x y)
  have low (i) := (D g).fair_low i (d i) (fair (g,!i) (g, i))
  exact offer (i := true) ((D g).with_token true (d true) (low true) (low (!true)))

lemma must_lose (p : Partitioned X) (po : Efficient (market D) X) (fair : EF k (market D) X)
    {i : Bool} (z : (D a).z ∈ X (a, i)) :
    ¬ (D a).M ⊆ X (a,true) ∪ X (a,false) := by
  intro full
  apply splice (a := a) (b := a) (T := ∅) p.1 po (can_get p.1 fair a)
    (fun n ↦ False.elim (n rfl)) (by simp)
  intro g j x h t
  left
  have eq {l} (e : x ∈ X (a,l)) : g = a := congrArg Prod.fst (p.1 h e)
  rcases t with (rfl|u)|u
  · exact eq z
  · exact (full u).elim eq eq
  exact False.elim u

/-- Transfers only from a, with the common good kept at a. -/
def Pattern (D : I → PairBlock G k) (a : I) (R : Set G) (f : R → I)
    (X : I × Bool → Set G) : Prop :=
  (D a).z ∈ X (a,true) ∧ (∀ x : R, x.val ∈ X (f x,true)) ∧
    ∀ g, (D g).M \ R ⊆ X (g,true) ∪ X (g,false)

theorem Family.need_two (d : Family D) (p : Partitioned X)
    (po : Efficient (market D) X) (fair : EF k (market D) X)
    {f : R → I} (pattern : Pattern D a R f X) :
    ¬ ∃ b, ∀ x, f x = b := by
  rintro ⟨b,h⟩
  obtain ⟨z,transfer,own⟩ := pattern
  have miss := must_lose p po fair z
  have kept {g i x} (u : x ∈ X (g, i)) (l : x ∉ R) {t} (m : x ∈ (D t).M) : g = t :=
    (own t ⟨m,l⟩).elim (fun y ↦ congrArg Prod.fst (p.1 u y))
      (fun y ↦ congrArg Prod.fst (p.1 u y))
  have no : X (a,false) ⊆ (D a).M := by
    intro x u
    rcases d.cover a x with rfl|⟨g,m⟩
    · have := congrArg Prod.snd (p.1 u z)
      contradiction
    have l : x ∉ R := by
      intro v
      have := congrArg Prod.snd (p.1 u (transfer ⟨x,v⟩))
      contradiction
    rwa [kept u l m]
  have pair : Disjoint (X (a,true)) (X (a,false)) :=
    disjoint_left.mpr fun _ x y ↦ Bool.false_ne_true (congrArg Prod.snd (p.1 y x))
  have win : (D a).Offer (fun i ↦ X (a, i)) (D a).M :=
    offer (i := true) ((D a).surrender true pair miss
      ((D a).fair_low true pair (fair (a,false) (a,true)))
      ((D a).fair_low false pair.symm (fair (a,true) (a,false))) no)
  have ne : a ≠ b := by
    intro e
    apply miss
    intro x m
    by_cases v : x ∈ R
    · left; rw [e,← h ⟨x,v⟩]; exact transfer ⟨x,v⟩
    exact own a ⟨m,v⟩
  apply splice p.1 po win (b := b) (fun _ ↦ can_get p.1 fair b)
  · apply disjoint_left.mpr
    rintro x m (rfl|u)
    · rw [d.common b a] at m
      exact (D a).outside m
    exact disjoint_left.mp (d.apart ne) m u
  intro g i x u t
  by_cases v : x ∈ R
  · exact .inr ((congrArg Prod.fst (p.1 u (transfer ⟨x,v⟩))).trans (h ⟨x,v⟩))
  rcases t with m|(rfl|m)
  · exact .inl (kept u v m)
  · rw [d.common b a] at u
    exact .inl (congrArg Prod.fst (p.1 u z))
  exact .inr (kept u v m)

end FairMany.PairBlock
