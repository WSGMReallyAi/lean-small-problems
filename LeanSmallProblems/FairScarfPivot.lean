module

public import LeanSmallProblems.FairScarfFace

/-! A nonempty face can acquire a new leader only at a repeated
coordinate. For a given repeated coordinate, the least-cost eligible
entrant gives the unique possible extension. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T V : Type*} {p : I → V → ℕ} {c : V → I}
  {i j r : I} {a b z : V} {X Y D : Set V}

variable {f : I → V}

/-- An entrant below all the old leaders, except perhaps at i. -/
def Eligible (p : I → V → ℕ) (f : I → V) (i : I) (z : V) :=
  ∀ j, j ≠ i → p j z < p j (f j)

def Next (p : I → V → ℕ) (f : I → V) (i : I) (z : V) :=
  Eligible p f i z ∧ ∀ a, Eligible p f i a → p i z ≤ p i a

lemma Next.unique (x : Next p f i a) (y : Next p f i b) (h : Injective (p i)) :
    a = b := h (le_antisymm (x.2 _ y.1) (y.2 _ x.1))

lemma eligible_up (d : Dominant p Y) (l : Leader p Y f) (e : Eligible p f i z) :
    p i (f i) ≤ p i z := by
  obtain ⟨j,b⟩ := d z
  have a := b _ (l j).1
  by_cases t : j = i
  · rwa [t] at a
  exact (a.not_gt (e j t)).elim

lemma Next.out (y : Next p f i z) (d : Dominant p Y) (l : Leader p Y f)
    (h : ∀ i, Injective (p i)) (n : i ≠ j) (g : f i = f j) : z ∉ Y := by
  intro m
  have b := h i (le_antisymm ((l i).2 _ m) (eligible_up d l y.1))
  exact (y.1 j n.symm).ne (by rw [b,g])

lemma Next.dominant (y : Next p f i z) (d : Dominant p Y) (l : Leader p Y f) :
    Dominant p (insert z Y) := by
  intro t
  by_cases g : Eligible p f i t
  · have e := y.2 _ g
    refine ⟨i,?_⟩
    rintro a (rfl|s)
    · exact e
    exact ((l i).2 _ s).trans ((eligible_up d l y.1).trans e)
  unfold Eligible at g
  push Not at g
  obtain ⟨j,n,b⟩ := g
  refine ⟨j,?_⟩
  rintro a (rfl|s)
  · exact (y.1 _ n).le.trans b
  exact ((l j).2 _ s).trans b

lemma repeated (x : Dominant p (insert z Y)) (l : Leader p Y f)
    (h : ∀ i, Injective (p i)) (v : p i (f i) < p i z) :
    ∃ j, i ≠ j ∧ f i = f j ∧ p j z ≤ p j (f j) := by
  obtain ⟨j,b⟩ := x (f i)
  have r := b z (mem_insert _ _)
  have m := h j (le_antisymm ((l j).2 _ (l i).1) (b _ (.inr (l j).1)))
  have n : i ≠ j := by rintro rfl; exact v.not_ge r
  exact ⟨j,n,m,r.trans (le_of_eq (by rw [m]))⟩

lemma next_of_eligible (x : Dominant p (insert z Y)) (l : Leader p Y f)
    (g : Eligible p f i z) : Next p f i z := by
  refine ⟨g,?_⟩
  intro a e
  obtain ⟨j,b⟩ := x a
  by_cases n : j = i
  · subst j; exact b _ (mem_insert _ _)
  exact ((e j n).not_ge (b _ (.inr (l j).1))).elim

variable [Finite V]

lemma choose_next (p : I → V → ℕ) (f : I → V) (i : I) (g : ∃ z, Eligible p f i z) :
    ∃ z, Next p f i z := by
  obtain ⟨z,s,h⟩ := Set.Finite.exists_minimalFor (p i)
    {z | Eligible p f i z} (by toFinite_tac) g
  exact ⟨z,s,fun t e ↦ le_of_not_gt fun b ↦ b.not_ge (h e b.le)⟩

omit [Finite V] in
lemma directions (x : Dominant p (insert z Y)) (l : Leader p Y f)
    (h : ∀ i, Injective (p i)) (s : z ∉ Y)
    (n : ∀ r t, r ≠ t → f r = f t → (r = i ∧ t = j) ∨ (r = j ∧ t = i)) :
    Next p f i z ∨ Next p f j z := by
  obtain ⟨r,b⟩ := x z
  have d (t) : p t z ≠ p t (f t) :=
    fun a ↦ s ((h t a).symm ▸ (l t).1)
  have u := (b (f r) (.inr (l r).1)).lt_of_ne (d r).symm
  obtain ⟨t,v,g,m⟩ := repeated x l h u
  have e : Eligible p f r z := by
    intro q a
    by_contra! k
    obtain ⟨o,w,y,_⟩ := repeated x l h (k.lt_of_ne (d q).symm)
    have h₁ := n _ _ v g
    have h₂ := n _ _ w y
    have eq : q = t := by
      rcases h₁ with ⟨l₁,l₂⟩|⟨l₁,l₂⟩ <;> rcases h₂ with ⟨l₃,_⟩|⟨l₃,_⟩
      · exact (a (l₃.trans l₁.symm)).elim
      · exact l₃.trans l₂.symm
      · exact l₃.trans l₂.symm
      exact (a (l₃.trans l₁.symm)).elim
    subst q
    exact d t (le_antisymm m k)
  have y := next_of_eligible x l e
  rcases n _ _ v g with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl y
  exact Or.inr y

end FairMany.Scarf
