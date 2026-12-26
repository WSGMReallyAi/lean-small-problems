module

public import LeanSmallProblems.FairLadderRows
public import LeanSmallProblems.FairCeilingThird

/-! Deriving simultaneous personal prices. Proofs of small-bundle
exclusions may use other exclusions and any number of premises.
A stopped profile validates the entire derivation. -/
@[expose] public section
namespace FairMany.Ladder
open Set Growing Front Ceiling Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H L X Y : I → Set G} {E : Policy I G} {K p : I → ℕ}
  {i j : I} {A : Set G} {s t k : ℕ}

/-- A local reserve of one good. -/
abbrev one : Stock I G := fun _ _ ↦ 1

/-- All coordinates tested at an obstacle have a common lower bound.
A derivation can use a different input threshold at each application
of the rule, and can reuse the same intermediate bounds. -/
inductive Price (u : I → Set G → R) (K : I → ℕ) (F : I → Set G) : I → ℕ → Prop where
  | seed {i : I} {s t : ℕ}
      (h : ∀ j, j ≠ i → ∀ B : Set G, B.ncard ≤ s → u j B ≤ u j (F j))
      (test : Quota (u i) (K i + s) t) : Price u K F i t
  | first {i : I} {t : ℕ} (test : Quota (u i) (K i) t) : Price u K F i t
  | floor {i : I} {t : ℕ} (h : ∀ A : Set G, A.ncard ≤ t → u i A < u i (F i)) :
      Price u K F i t
  | smaller {i : I} {s t : ℕ} (h : Price u K F i t) (z : s ≤ t) : Price u K F i s
  | raise {i : I} {s t : ℕ} (h : ∀ j, j ≠ i → Price u K F j s)
      (test : Quota (u i) (K i + s) t) : Price u K F i t

variable [Finite G]

theorem Price.valid (d : Price u K F i t) (hu : ∀ i, StrictMono (u i))
    (g : Meets u F H) (a : Obstacle u K E one H) :
    ∀ A : Set G, A.ncard ≤ t → u i A < u i (H i) := by
  induction d with
  | @seed i s t h test =>
    intro A c
    obtain ⟨Y,_,y⟩ := a i
    have v := fail_forces (s := s) hu y.base y.bad fun j e B w ↦ (h j e B w).trans (g j)
    exact lt_of_not_ge fun w ↦ c.not_gt (test.forces (hu i) v fun _ h ↦
      (y.pieces h).trans w)
  | @first i t test =>
    intro A c
    obtain ⟨Y,_,y⟩ := a i
    exact lt_of_not_ge fun w ↦ c.not_gt (y.pays hu test w)
  | floor h => exact fun A z ↦ (h A z).trans_le (g _)
  | smaller _ z ih => exact fun A c ↦ ih A (c.trans z)
  | @raise i s t _ test ih =>
    intro A c
    obtain ⟨Y,_,y⟩ := a i
    have v := fail_forces (s := s) hu y.base y.bad fun j e B h ↦ (ih j e B h).le
    exact lt_of_not_ge fun w ↦ c.not_gt (test.forces (hu i) v fun _ h ↦
      (y.pieces h).trans w)

theorem Endpoint.rate (e : Endpoint u K E one F H) (hu : ∀ i, StrictMono (u i))
    (d : ∀ i, Price u K F i (p i)) : Rate u H p := by
  obtain ⟨_,r⟩ := e.path
  exact fun i ↦ (d i).valid hu r.up e.rows

/-- A given target may use all prices except its own. -/
theorem Obstacle.depth (a : Obstacle u K E one H) (hu : ∀ i, StrictMono (u i))
    (r : Rate u H p) (i : I) (d : ∀ j, j ≠ i → s ≤ p j) :
    ∃ Y, OwnerRow u (K i) H i 1 Y ∧ K i + s < (Y i).ncard := by
  obtain ⟨Y,_,y⟩ := a i
  exact ⟨Y,y,fail_forces hu y.base y.bad fun j e B h ↦ (r j B (h.trans (d j e))).le⟩

variable [Fintype I]

theorem Obstacle.cost (a : Obstacle u K E one H) (hu : ∀ i, StrictMono (u i))
    (r : Rate u H p) (i : I) (d : ∀ j, j ≠ i → s ≤ p j) :
    Nat.card I + K i + (∑ j, p j) + s ≤ Nat.card G + p i := by
  obtain ⟨_,y,z⟩ := a.depth hu r i d
  have := r.total y.part.1 y.base i
  omega

theorem Obstacle.bound (a : Obstacle u K E one H) (hu : ∀ i, StrictMono (u i))
    (r : Rate u H p) (i : I) :
    ∃ j, j ≠ i ∧ Nat.card I + K i + (∑ l, p l) + p j ≤ Nat.card G + p i := by
  obtain ⟨Y,_,y⟩ := a i
  have z := r.total y.part.1 y.base i
  by_contra! v
  have d := fail_forces (s := (Y i).ncard - K i) hu y.base y.bad (by
    intro j e B h
    exact (r j B (by have := v j e; omega)).le)
  omega

theorem Obstacle.third (r : Rate u H p) (x : Feasible X) (m : Meets u H X)
    (g : outside_claim u K H i j X) :
    ∃ l ∈ others i j, Nat.card I + K i + (∑ l, p l) + p l ≤ Nat.card G + p i := by
  obtain ⟨A,_,h,_,_,l,d,v,_⟩ := g
  have z : p l < A.ncard := lt_of_not_ge fun c ↦ (r _ _ c).not_ge ((m l).trans v.le)
  have := r.total x m i
  exact ⟨l,d,by omega⟩

variable [Nonempty I]

theorem Endpoint.pair (a : Endpoint u K (failures u K) one F H)
    (hu : ∀ i, StrictMono (u i)) (hk : ∀ i, 0 < K i)
    (n : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y)
    (r : Rate u H p) (e : i ≠ j) (m : Nat.card G ≤ Nat.card I + K i + K j) :
    ∃ l ∈ others i j,
      Nat.card I + K i + (∑ l, p l) + p l ≤ Nat.card G + p i ∨
      Nat.card I + K j + (∑ l, p l) + p l ≤ Nat.card G + p j := by
  have live (l) (A : Set G) (z : u l (H l) ≤ u l A) : A.Nonempty := by
    apply (ncard_pos (by toFinite_tac)).mp
    exact (Nat.zero_le _).trans_lt (lt_of_not_ge fun h ↦ (r l A h).not_ge z)
  have h : RecoverAt u K (fun _ ↦ 1) H := fun Y y p m j d ↦ a.ready.2 j Y y p m d
  obtain ⟨X,Y,v,_⟩ := Front.switch hu a.ready.1 h (fun _ ↦ Nat.zero_lt_one) n e
  rcases v.third hu live hk m with g | g
  · obtain ⟨l,t,c⟩ := Obstacle.third r v.first.part.1 v.first.base g
    exact ⟨l,t,.inl c⟩
  obtain ⟨l,t,c⟩ := Obstacle.third r v.last.part.1 v.last.base g
  exact ⟨l,by rwa [other_comm],.inr c⟩

end FairMany.Ladder
