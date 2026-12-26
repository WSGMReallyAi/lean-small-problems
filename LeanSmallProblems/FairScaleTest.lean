module

public import LeanSmallProblems.FairScaleCore

/-! Any k deletions, any number of people. Ties at distance k are
allowed, with at most one exceptional flat layer holder at each
reachable level. -/
@[expose] public section
namespace FairMany.Scale
open Set Growing Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {w : Set G → R} {X : I → Set G} {k r : ℕ} {A B : Set G}

def Strong (u : I → Set G → R) (k : ℕ) :=
  ∃ X, Partitioned X ∧ Efficient u X ∧ Every u X k

def StrictGap (w : Set G → R) (k : ℕ) :=
  ∀ C A : Set G, C.ncard + k = A.ncard → w C < w A

lemma StrictGap.weak (g : StrictGap w k) : Gap w k := fun C A z ↦ (g C A z).le

variable [Finite G]

lemma Strong.solution (x : Strong u k) (hu : ∀ i, StrictMono (u i)) : Solution u k := by
  obtain ⟨Y,p,t,e⟩ := x
  exact ⟨Y,p,t,e.uniform hu⟩

lemma Layer.bad (x : Layer w k r B) (g : Gap w k) : ¬ Quota w (k + r) r := by
  intro q
  have p := x.1
  obtain ⟨z,e⟩ := (ncard_pos (s := B) (by toFinite_tac)).mp (by omega)
  obtain ⟨D,c,t⟩ := x.2 z e
  rw [ncard_sdiff_singleton_of_mem e] at c
  obtain ⟨y,h,d⟩ := q.2 D B (by omega) p
  obtain ⟨C,v,l⟩ := x.2 y h
  rw [ncard_sdiff_singleton_of_mem h] at v
  rw [← l] at d
  have a := g C (B \ {z}) (by rwa [ncard_sdiff_singleton_of_mem e])
  exact d.not_ge (a.trans t.ge)

omit [LinearOrder R] in
lemma Layer.tie (x : Layer w k r B) : ∃ C D, C.ncard = r ∧ D.ncard = k + r ∧ w C = w D := by
  have p := x.1
  obtain ⟨z,e⟩ := (ncard_pos (s := B) (by toFinite_tac)).mp (by omega)
  obtain ⟨D,c,t⟩ := x.2 z e
  have := ncard_sdiff_singleton_of_mem e
  exact ⟨D,B \ {z},by omega,by omega,t⟩

lemma Layer.impossible (x : Layer w k r B) (g : StrictGap w k) : False := by
  obtain ⟨C,D,c,d,e⟩ := x.tie
  exact (g C D (by omega)).ne e

variable [Finite I] [Nonempty I]

theorem two_layers (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Gap (u i) k) (no : ¬ Strong u k) :
    ∃ r, 0 < r ∧ Nat.card I * r + k + 1 ≤ Nat.card G ∧
      ∃ i j, i ≠ j ∧ (∃ A, Layer (u i) k r A) ∧ ∃ B, Layer (u j) k r B := by
  obtain ⟨r,S,g⟩ := every_core hu hk gap no
  obtain ⟨i,l,j,d,e⟩ := g.two
  obtain ⟨Y,y,_⟩ := g.rows i l
  obtain ⟨Z,z,_⟩ := g.rows j d
  exact ⟨r,g.pos,g.size,i,j,e,⟨Y i,y.tie⟩,Z j,z.tie⟩

/-- For each relevant r, the single possible exception may be different. -/
theorem one_layer (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Gap (u i) k)
    (h : ∀ r, 0 < r → Nat.card I * r + k + 1 ≤ Nat.card G →
      ∀ i j A B, Layer (u i) k r A → Layer (u j) k r B → i = j) : Strong u k := by
  by_contra n
  obtain ⟨_,a,c,_,_,e,⟨_,x⟩,_,y⟩ := two_layers hu hk gap n
  exact e (h _ a c _ _ _ _ x y)

theorem one_quota (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Gap (u i) k)
    (test : ∀ r, 0 < r → Nat.card I * r + k + 1 ≤ Nat.card G →
      ∃ i, ∀ j, j ≠ i → Quota (u j) (k + r) r) : Strong u k := by
  apply one_layer hu hk gap
  intro r a c i j A B x y
  obtain ⟨l,t⟩ := test _ a c
  have same (i) (A) (p : Layer (u i) k r A) : i = l :=
    by_contradiction fun h ↦ p.bad (gap i) (t _ h)
  exact (same i A x).trans (same j B y).symm

theorem strict (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, StrictGap (u i) k) : Strong u k :=
  one_layer hu hk (fun i ↦ (gap i).weak)
    (fun _ _ _ i _ _ _ x _ ↦ (x.impossible (gap i)).elim)

theorem less_than_twice (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (gap : ∀ i, Gap (u i) k)
    (m : Nat.card G ≤ Nat.card I * 2 + k)
    (test : ∀ i j A B, Layer (u i) k 1 A → Layer (u j) k 1 B → i = j) : Strong u k := by
  apply one_layer hu hk gap
  intro r p c
  have e : Nat.card I * r < Nat.card I * 2 := by omega
  have := Nat.lt_of_mul_lt_mul_left e
  rwa [show r = 1 by omega]

end FairMany.Scale
