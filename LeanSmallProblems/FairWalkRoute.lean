module

public import LeanSmallProblems.FairWalkPrice

/-! Price inequalities for an arbitrary payment at the end of a chain
of singleton trades. A large donor need not be at the start. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Front Ceiling Raise Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {p q j i : I} {A : Set G} {S D : Set I}
  {h b k r : ℕ}

lemma high_price (a : Window u k r F)
    (l : I) (v : u l (F l) < u l (X l)) : l ∈ Big X := by
  have := a.expense v
  have := a.pos
  change (X l).ncard ≠ 1
  omega

variable [Finite I]

lemma turn (x : Meets u F X) (v : ∀ i, u i ∅ < u i (F i))
    (b : high u F X ⊆ D) (t : q ∈ Reach u F (offer X D) p) :
    ∃ f, Turn u F X (units u F) D p q f := by
  obtain ⟨g,a,e,s⟩ := move t
  let f := Equiv.ofBijective g ⟨a,Finite.surjective_of_injective a⟩
  have ok (l) (h : l ≠ q) : l = f l ∨ (f l ∉ D ∧ u l (F l) ≤ u l (X (f l))) := by
    rcases s l h with c|c
    · exact .inl c
    change u l (F l) ≤ u l (offer X D (f l)) at c
    by_cases d : f l ∈ D
    · rw [show offer X D (f l) = ∅ by simp [offer,d]] at c
      exact False.elim ((v l).not_ge c)
    rw [offer_eq X d] at c
    exact .inr ⟨d,c⟩
  refine ⟨f,e,?_,?_,?_⟩
  · intro l d
    rcases ok l d with r|r
    · rw [← r]; exact x l
    exact r.2
  · intro l d
    rcases ok l d with r|r
    · rw [← r]
    have n : ¬ u (f l) (F (f l)) < u (f l) (X (f l)) := fun e ↦ r.1 (b e)
    exact units_le.trans (by simp [units,n])
  intro l d n
  obtain ⟨i,r⟩ := f.surjective l
  have ne : i ≠ q := fun h ↦ n ((show f q = p from e).symm.trans ((congrArg f h.symm).trans r))
  have eq := (ok i ne).resolve_right (fun t ↦ t.1 (r.symm ▸ d))
  exact (eq.trans r) ▸ r

variable [Finite G]

omit [Finite I] in
lemma priced [Fintype I] (a : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) : Best u F X (units u F) := by
  intro Y y m
  have := x.total a hu
  have := a.lower hu y m
  omega

theorem route (a : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (v : ∀ i, u i ∅ < u i (F i)) (o : high u F X ⊆ D)
    (t : q ∈ Reach u F (offer X D) p) (d : j ∈ D)
    (c : Enough u F j b) (w : A ⊆ X j) (e : u q (F q) ≤ u q A) :
    (p = j → units u F p (X p) ≤ units u F q A) ∧
    (p ≠ j → units u F p (X p) + units u F j (X j) ≤ units u F q A + b) := by
  let := Fintype.ofFinite I
  obtain ⟨f,y⟩ := turn x.pay v o t
  have s := priced a hu x
  constructor
  · rintro rfl
    exact y.single s x.feasible w e
  intro n
  by_cases m : A.ncard + b ≤ (X p).ncard + (X j).ncard
  · exact y.pair s x.feasible c d n w e m (fun B e ↦ units_le.trans e.le)
  unfold units
  split_ifs <;> omega

theorem large_start (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Camp u F h S X)
    (pbig : (X p).ncard = k + r + 1) (t : q ∈ Reach u F (offer X (Big X)) p)
    (jbig : j ∈ Big X) (w : A ⊆ X j) (e : u q (F q) ≤ u q A) :
    units u F j (X j) ≤ units u F q A := by
  have v := route z hu x (a.live hu) (fun l ↦ high_price a l) t jbig (a.large j) w e
  by_cases n : p = j
  · rw [← n]; exact v.1 n
  have u := v.2 n
  rw [units_hi (x.up p (x.big hu a pbig)),pbig] at u
  omega

theorem large_end (a : Window u k r F) (z : Limit u F h)
    (hu : ∀ i, StrictMono (u i)) (x : Camp u F h S X)
    (jbig : (X j).ncard = k + r + 1) (t : q ∈ Reach u F (offer X (Big X)) p)
    (w : A ⊆ X j) (e : u q (F q) ≤ u q A) :
    units u F p (X p) ≤ units u F q A := by
  have d : j ∈ Big X := by change (X j).ncard ≠ 1; have := a.pos; omega
  have v := route z hu x (a.live hu) (fun l ↦ high_price a l) t d (a.large j) w e
  by_cases n : p = j
  · exact v.1 n
  have u := v.2 n
  rw [units_hi (x.up j (x.big hu a jbig)),jbig] at u
  omega

end FairMany.Walk
