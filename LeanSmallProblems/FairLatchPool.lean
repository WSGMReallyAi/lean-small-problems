module

public import LeanSmallProblems.FairLatchExit

/-! A strict claim releases an identified package while improving its recipient. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

variable [Finite G]

/-- Both the donor's complement and the recipient's old goods
can be reserved, with the recipient strictly above the actual PO value. -/
theorem claim_pool (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (g : Scale.Claim u X k q j A) :
    ((X q ∪ X j) \ A).ncard = k + (X q).ncard ∧
    ∃ Z, Feasible Z ∧ Z q = A ∧ Z j = (X q ∪ X j) \ A ∧
      (∀ i, i ≠ q → i ≠ j → Z i = X i) ∧
      (∀ i, i ≠ j → u i (X i) ≤ u i (Z i)) ∧ u q (X q) < u q (Z q) := by
  obtain ⟨Z,z,l,r,o⟩ := split_stock x (g.ne hu) (g.sub.trans subset_union_right)
  have d := ncard_sdiff_add_ncard_of_subset (g.sub.trans
    (subset_union_right (s := X q) (t := X j)))
  rw [ncard_union_eq (disjoint_left.mpr fun _ a b ↦ g.ne hu (x a b))] at d
  refine ⟨by have := g.count; omega,Z,z,l,r,o,?_,by rw [l]; exact g.want⟩
  intro i v
  by_cases e : i = q
  · rw [e,l]; exact g.want.le
  rw [o _ e v]

/-- Maximum number of goods that can be offered to a single
exception while everyone else is paid, expressed as an upper bound. -/
def LimitAt (u : I → Set G → R) (F : I → Set G) (i : I) (b : ℕ) :=
  ∀ A, Available u F i A → A.ncard ≤ b

omit [Finite G] in
lemma LimitAt.mono (e : LimitAt u F i b) (g : Meets u F H) : LimitAt u H i b :=
  fun _ a ↦ e _ (a.lower g)

lemma LimitAt.price (e : LimitAt u F j b) (hu : ∀ i, StrictMono (u i))
    (x : Feasible X) (m : Meets u F X) (g : Scale.Claim u X k q j A) :
    k + (X q).ncard ≤ b := by
  obtain ⟨c,Z,z,_,v,_,w,_⟩ := claim_pool hu x g
  rw [← c]
  exact e _ ⟨Z,z,v.symm.subset,fun i h ↦ (m i).trans (w _ h)⟩

lemma LimitAt.pool (l : LimitAt u F i b) (e : i ≠ j)
    (x : Feasible X) (a' : a ∈ X i) (t : Available u F i (X j ∪ (X i \ {a}))) :
    (X j).ncard + (X i).ncard ≤ b + 1 := by
  have z := l _ t
  have ds : Disjoint (X j) (X i \ {a}) := disjoint_left.mpr fun _ p q ↦ e (x q.1 p)
  rw [ncard_union_eq ds,
    ncard_sdiff_singleton_of_mem a'] at z
  omega

lemma LimitAt.singleton (l : LimitAt u F j (k + 1)) (hu : ∀ i, StrictMono (u i))
    (v : ∀ i, u i ∅ < u i (F i)) (x : Feasible X) (m : Meets u F X)
    (g : Scale.Claim u X k q j A) : (X q).ncard = 1 := by
  have := l.price hu x m g
  have := Axis.size_pos v m q
  omega

end FairMany.Ceiling
