module

public import LeanSmallProblems.FairWeaveCross

/-! A transversal restriction on the entire Pareto family. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t r b : ℕ}

theorem hit (m : ∀ i, StrictMono (u i)) (size : Nat.card G = Nat.card I + k + d)
    (n : 3 ≤ Nat.card I) (pay : d + 1 ≤ b + r) (cost : (Nat.card I - 1) * r ≤ k)
    (br : b < r) (no : ¬ solved u k)
    {i j : I} (ne : i ≠ j) {A B : Set G} (a : high u i A b) (x : A.ncard ≤ r)
    (y : B.ncard = b) (best : ∀ D : Set G, D.ncard ≤ b → u j D ≤ u j B) :
    (A ∩ B).Nonempty := by
  have low := Nat.mul_le_mul_right r (show 2 ≤ Nat.card I - 1 by omega)
  have e := ncard_union_le A B
  obtain ⟨g,f⟩ := (ncard_pos (toFinite _)).mp
    (show 0 < (A ∪ B)ᶜ.ncard by rw [ncard_compl]; omega)
  have out : g ∉ B := fun h ↦ f (.inr h)
  by_contra z
  apply no
  apply restart m size n pay cost ne a (B := insert g B) _ _ x
    (by rw [ncard_insert_of_notMem out]; omega)
  · intro D h
    exact (best _ h).trans_lt (m j (ssubset_insert out))
  apply disjoint_left.mpr
  intro w p q
  rcases mem_insert_iff.mp q with rfl|h
  · exact f (.inl p)
  exact z ⟨w,p,h⟩

/-- Every top b-set of a different person must hit both disjoint
packets, simultaneously for all choices of the Pareto points. -/
theorem links (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I) (ht : 2 ≤ t)
    (size : Nat.card G = Nat.card I + k + (2 * t - 1))
    (pay : 2 * t ≤ b + r) (cost : (Nat.card I - 1) * r ≤ k)
    (bt : b < t) (no : ¬ solved u k)
    {i l j : I} {Y : I → Set G} {A B : Set G} (p : Point u k t i Y j A)
    (ne : i ≠ l) (y : B.ncard = b) (best : ∀ D : Set G, D.ncard ≤ b → u l D ≤ u l B) :
    (Y i ∩ B).Nonempty ∧ (A ∩ B).Nonempty ∧ 2 ≤ b := by
  have own := p.own
  have v := p.amount
  have big : high u i (Y i) b := by
    obtain ⟨H,_,s,_,strict⟩ := choose_best m i univ (t := t) (by rw [ncard_univ]; omega)
    exact fun D z ↦ (strict D (subset_univ _) (by omega)).trans_le (p.top H s.le)
  have first := hit m size n (by omega : 2*t-1+1 ≤ b+r) cost (by omega) no ne
    big (by omega) y best
  have second := hit m size n (by omega : 2*t-1+1 ≤ b+r) cost (by omega) no ne
    (A := A) (fun D z ↦ (big D z).trans p.only.2.1) (by omega) y best
  refine ⟨first,second,?_⟩
  obtain ⟨g,g₁,g₂⟩ := first
  obtain ⟨w,w₁,w₂⟩ := second
  have diff : g ≠ w := fun eq ↦ p.ne (p.part.1 g₁ (eq.symm ▸ p.inside w₁))
  have bound := ncard_le_ncard (show ({g,w} : Set G) ⊆ B by
    intro x h
    rcases h with rfl|h
    · exact g₂
    rw [mem_singleton_iff] at h
    exact h.symm ▸ w₂)
  rwa [ncard_pair diff,y] at bound

end FairMany.Weave
