module

public import LeanSmallProblems.FairScarfPivot

/-! The two extensions of every interior face. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T V : Type*} {p : I → V → ℕ} {c : V → I}
  {i j r : I} {a b z : V} {X Y D : Set V}

variable [Finite I] [Finite V] {f : I → V}

omit [Finite I] in
lemma Next.insert (y : Next p f i z) (d : Dominant p Y) (k : Y.ncard + 1 = Nat.card I)
    (l : Leader p Y f) (h : ∀ i, Injective (p i)) (n : i ≠ j) (g : f i = f j) :
    insert z Y ∈ Cells p Y := by
  refine ⟨⟨y.dominant d l,?_⟩,subset_insert _ _⟩
  rwa [ncard_insert_of_notMem (y.out d l h n g)]

theorem pair (d : Dominant p Y) (k : Y.ncard + 1 = Nat.card I)
    (h : ∀ i, Injective (p i)) (w : Y.Nonempty)
    (e : ∀ f, Leader p Y f → ∀ i, ∃ z, Eligible p f i z) :
    (Cells p Y).ncard = 2 := by
  obtain ⟨f,l⟩ := leader p w
  obtain ⟨i,j,n,g,u⟩ := duplicate (f := f) (by rw [l.range d h,k])
  obtain ⟨a,m⟩ := choose_next p f i (e f l i)
  obtain ⟨b,v⟩ := choose_next p f j (e f l j)
  have s := m.insert d k l h n g
  have t := v.insert d k l h n.symm g.symm
  have o : insert a Y ≠ insert b Y := by
    intro r
    have y := mem_insert a Y
    rw [r] at y
    rcases y with rfl|o
    · exact (v.1 _ n).not_ge (eligible_up d l m.1)
    exact m.out d l h n g o
  have eq : Cells p Y = {insert a Y,insert b Y} := by
    refine Subset.antisymm ?_ (insert_subset s (singleton_subset_iff.mpr t))
    rintro X ⟨⟨x,r⟩,b'⟩
    obtain ⟨z,o',rfl⟩ := enlarge b' (k.trans r.symm)
    rcases directions x l h o' u with w|w
    · rw [w.unique m (h i)]
      exact Or.inl rfl
    rw [w.unique v (h j)]
    exact Or.inr rfl
  rw [eq,ncard_pair o]

end FairMany.Scarf
