module

public import LeanSmallProblems.FairLeafSize

/-! A simultaneous replacement theorem under the total-use bound. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G]

theorem jointly_count (hu : ∀ j, StrictMono (u j)) (w : Feasible W) (x : Feasible X)
    (h : ∀ j, (W j).Nonempty) (f : Fails u X k (X i)) (e : (X i).ncard = k + s)
    (m : Nat.card G ≤ Nat.card I + k + (Free W).ncard)
    (p : ∀ j ∈ Wants u X k i, s ≤ (W j).ncard ∧ (2 ≤ (W j).ncard ∨ j ∈ Path W X i ∅)) :
    Jointly u W X k i := by
  by_cases a : Blocked u W X k i
  · obtain ⟨_,g,o,_⟩ := a.saturated hu w x h f m
    apply jointly_released hu w x f e
    intro j z
    obtain ⟨c,t⟩ := p _ z
    refine c.trans (release_size w x h m g.ge (Wants.ne hu z) ?_)
    rcases t with t|t
    · by_contra d
      have := o j d
      omega
    exact t
  exact jointly_single hu w x a

omit [Finite I] [Finite G] in
theorem Jointly.replace (a : Jointly u W X k i) :
    ∃ Y, Feasible Y ∧ Y i = W i ∧
      (∀ j, Y j = W j ∨ Y j = X j ∨ Scale.Claim u X k j i (Y j)) ∧
      ∃ q, Scale.Claim u X k q i (Y q) := by
  obtain ⟨T,P,Y,b,y⟩ := a
  refine ⟨Y,y.1,y.2.2.1 _ path_root,fun j ↦ ?_,?_⟩
  · by_cases g : j ∈ T
    · right; right; rw [y.2.1 _ g]; exact b.2.2 _ g
    by_cases d : j ∈ Path W X i T
    · exact Or.inl (y.2.2.1 _ d)
    exact Or.inr (Or.inl (y.2.2.2 _ (fun h ↦ h.elim d g)))
  obtain ⟨q,t⟩ := b.1
  exact ⟨q,by rw [y.2.1 _ t]; exact b.2.2 _ t⟩

end FairMany.Retain
