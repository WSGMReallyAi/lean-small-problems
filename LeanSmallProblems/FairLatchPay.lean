module

public import LeanSmallProblems.FairLatchOrder

/-! Recover the outside floors and all but one of the actual priority utilities. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}


variable {b₀ : I → ℕ}
variable [Finite G]

/-- The number of goods released is larger by at least one when the
chosen group member does not itself fail. -/
theorem Choice.pay (a : Choice u H X k S F Y i) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) :
    ∃ W, Feasible W ∧ Meets u H W ∧
      (∀ j ∈ S, j ≠ i → u j (Y j) ≤ u j (W j)) ∧
      (W i).ncard ≤ b₀ i ∧ k + 1 ≤ (Free W).ncard + b₀ i ∧
      (Y i).ncard ≤ (Free W).ncard + b₀ i ∧
      (¬ Fails u Y k (Y i) → k + (Y i).ncard ≤ (Free W).ncard + b₀ i ∧
        2 ≤ (Y i).ncard) := by
  obtain ⟨_,v,z,e,n⟩ := a.release.size hu a.hold.part.1
  obtain ⟨W,w,m,t,_,l,_,b⟩ := (d.inside i a.mem).pay a.low z v
  refine ⟨W,w,m,fun j g r ↦ ?_,l,z.trans b,e.trans b,fun h ↦
    ⟨(n h).1.trans b,(n h).2⟩⟩
  rw [← a.equal j g]
  exact t _ r

/-- At an exact stock limit every failed owner belongs to the group,
has k+1 goods, and is challenged only by singleton holders. -/
theorem Choice.exact (a : Choice u H X k S F Y i) (d : Terms u H k S b₀)
    (hu : ∀ i, StrictMono (u i)) (z : Space.Cap u H r) (l : b₀ i + r ≤ k + 1) :
    Fails u Y k (Y i) ∧ (Y i).ncard = k + 1 ∧
      (∀ q A, Scale.Claim u Y k q i A → (Y q).ncard = 1) ∧
      ∃ W, Feasible W ∧ Meets u H W ∧ (Free W).ncard = r ∧
        ∀ j ∈ S, j ≠ i → u j (Y j) ≤ u j (W j) := by
  obtain ⟨W,w,m,t,_,b,p,n⟩ := a.pay d hu
  have y := z W w m
  have f : Fails u Y k (Y i) := by
    by_contra h
    obtain ⟨_,_⟩ := n h
    omega
  have cap : LimitAt u H i (k + 1) := by
    intro A v
    by_contra! h
    obtain ⟨Z,c,g,_,_,_,_,u'⟩ := (d.inside i a.mem).pay (F := H) (fun _ ↦ le_rfl)
      h.le v
    have := z _ c g
    omega
  have := fail_large hu f
  exact ⟨f,by omega,fun _ _ ↦ (cap.mono a.low).singleton hu a.tight.positive
    a.hold.part.1 a.hold.base,W,w,m,by omega,t⟩

variable [Finite I]

theorem Terms.room (d : Terms u H k S b₀) (hu : ∀ i, StrictMono (u i))
    (v : 0 < k) (n : ¬ Solution u k) (x : Feasible X) (m : Meets u H X)
    (p : ∀ i ∈ S, u i ∅ < u i (X i)) (b : ∀ i ∈ S, b₀ i + r ≤ k + 1) :
    Space.Room u H r := by
  obtain ⟨_,_,i,a⟩ := d.choose hu v n x m p
  obtain ⟨W,w,g,_,_,l,_⟩ := a.pay d hu
  exact ⟨W,w,g,by have := b i a.mem; omega⟩

end FairMany.Ceiling
