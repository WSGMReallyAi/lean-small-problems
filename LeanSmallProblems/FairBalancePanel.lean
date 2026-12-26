module

public import LeanSmallProblems.FairBalanceWall

/-! A return that preserves the floor vector may still give up some
actual utilities. If an entire protected projection survives, one
remaining item suffices for a contradiction. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}


def Drop (u : I → Set G → R) (W X : I → Set G) (S : Set I) :=
  {j ∈ S | u j (W j) < u j (X j)}

lemma Plan.protect (y : Plan W X P T D Y)
    (p : ∀ j ∈ T, u j (X j) ≤ u j (P j)) (a : Disjoint D (Drop u W X S)) :
    ∀ j ∈ S, u j (X j) ≤ u j (Y j) := by
  intro j s
  by_cases d : j ∈ T
  · rw [y.2.1 _ d]; exact p _ d
  by_cases e : j ∈ D
  · rw [y.2.2.1 _ e]
    exact le_of_not_gt fun h ↦ disjoint_left.mp a e ⟨s,h⟩
  rw [y.2.2.2 _ (fun h ↦ h.elim e d)]

variable [Finite I] [Finite G]

theorem Plan.panel (y : Plan W X (fun _ ↦ A) {q} D Y)
    (hu : ∀ j, StrictMono (u j)) (w : Feasible W) (x : Panel u F S X) (g : S.Nonempty)
    (p : Meets u F W) (e : ∀ j, u j ∅ < u j (W j)) (v : Meets u W X)
    (a : q ∉ D) (b : i ∈ D) (l : Scale.Claim u X k q i A)
    (c : Disjoint D (Drop u W X S)) :
    q ∉ S ∧ Nat.card G = Nat.card I + k + (Free W).ncard + Credit W X {i} {q} D := by
  have r := y.protect (u := u) (by rintro j (rfl : j = q); exact l.want.le) c
  have t := y.meet v (by rintro j (rfl : j = q); exact (v _).trans l.want.le)
  have f : Meets u F Y := fun j ↦ (p _).trans (t j)
  have z := x.all_used hu g y.1 f r
  have h := y.actual w x.part.1 e v a b l
  rw [z,ncard_empty,zero_add] at h
  refine ⟨fun o ↦ l.want.not_ge ?_,h⟩
  have := x.top _ y.1 f r q o
  rwa [y.2.1 _ rfl] at this

theorem panel_cut (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (x : Panel u F S X) (g : S.Nonempty) (p : Meets u F W) (e : ∀ j, u j ∅ < u j (W j))
    (v : Meets u W X) (l : Scale.Claim u X k q i A) (d : Disjoint A (Gate W X i {q})) :
    (Path W X i {q} ∩ Drop u W X S).Nonempty ∨
    (q ∉ S ∧ Nat.card G = Nat.card I + k + (Free W).ncard +
      Credit W X {i} {q} (Path W X i {q})) := by
  rw [← not_disjoint_iff_nonempty_inter,or_iff_not_imp_left,not_not]
  intro c
  have b : i ∉ ({q} : Set I) := (l.ne hu).symm
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨Y,y⟩ := gate_plan w x.part.1 b t (by rw [single_items]; exact l.sub)
    (by rwa [single_items])
  exact y.panel hu w x g p e v (disjoint_singleton_right.mp (path_cut b)) path_root l c

theorem panel_outside (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (x : Panel u F S X) (g : S.Nonempty) (p : Meets u F W) (e : ∀ j, u j ∅ < u j (W j))
    (v : Meets u W X) (a : Disjoint (Path W X i ∅) (Drop u W X S))
    (f : Fails u X k (X i)) :
    Nat.card I + k + (Free W).ncard ≤ Nat.card G := by
  by_cases h : Blocked u W X k i
  · have := h.threshold hu w x.part.1 (Axis.positive e (show Meets u W W from fun _ ↦ le_rfl)) f
    omega
  unfold Blocked at h
  push Not at h
  obtain ⟨q,A,l,d⟩ := h
  have b : i ∉ ({q} : Set I) := (l.ne hu).symm
  rcases panel_cut hu w x g p e v l (by rw [Set.disjoint_iff_inter_eq_empty]; exact d) with
    ⟨j,t,r⟩|⟨_,z⟩
  · exact (disjoint_left.mp a (force_mono (empty_subset _)
      (disjoint_singleton_left.mpr b) t).1 r).elim
  omega

end FairMany.Retain
