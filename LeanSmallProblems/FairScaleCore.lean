module

public import LeanSmallProblems.FairScaleLayer
public import LeanSmallProblems.FairLocalPeel

/-! A common level for a whole group of actual envy constraints.
Rank each level independently. A uniform failure requires a row for
every member of one group and every residual in each such row. -/
@[expose] public section
namespace FairMany.Scale
open Set Growing Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {v : I → Set G → ℕ} {f : ℕ → I → ℕ} {L k r : ℕ}
  {X : I → Set G} {i j : I} {A B : Set G} {S T : Set I}

/-- A whole row can be tested even if only one claim is of interest. -/
structure Row (u : I → Set G → R) (k r : ℕ) (S : Set I) (j : I) (X : I → Set G) :
    Prop where
  part : Partitioned X
  po : Efficient u X
  paid : Bottom u X r
  tie : Layer (u j) k r (X j)
  hit : ∃ i A, Claim u X k i j A
  all : ∀ {i A}, Claim u X k i j A → i ∈ S ∧ Edge u X k r i j A

/-- P can impose further properties on the owner and allocation. -/
structure Core (u : I → Set G → R) (k r : ℕ) (S : Set I)
    (P : I → (I → Set G) → Prop) : Prop where
  pos : 0 < r
  size : Nat.card I * r + k + 1 ≤ Nat.card G
  live : S.Nonempty
  rows : ∀ j ∈ S, ∃ X, Row u k r S j X ∧ P j X

variable {P : I → (I → Set G) → Prop}

lemma Row.mono (x : Row u k r T j X) (d : T ⊆ S) : Row u k r S j X where
  part := x.part
  po := x.po
  paid := x.paid
  tie := x.tie
  hit := x.hit
  all e := ⟨d (x.all e).1,(x.all e).2⟩

lemma Row.some (x : Row u k r S j X) : ∃ i ∈ S, ∃ A, Edge u X k r i j A := by
  obtain ⟨i,A,e⟩ := x.hit
  exact ⟨i,(x.all e).1,A,(x.all e).2⟩

lemma Core.two (a : Core u k r S P) : ∃ i ∈ S, ∃ j ∈ S, i ≠ j := by
  obtain ⟨j,d⟩ := a.live
  obtain ⟨_,x,_⟩ := a.rows j d
  obtain ⟨i,h,_,e⟩ := x.some
  exact ⟨i,h,j,d,e.ne⟩

variable [Finite G]

lemma Claim.row (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Exact u v L k) (x : Choice u (refineAt v f) X) :
    Row u k (X i).ncard {l | f (L * ((X i).ncard + k)) j ≤ f (L * ((X i).ncard + k)) l}
      j X := by
  refine ⟨x.part,x.po,g.bottom hu b.toBand x,g.boundary hu b x,⟨i,A,g⟩,?_⟩
  intro l B h
  have d : (X l).ncard = (X i).ncard := by
    have := (g.boundary hu b x).1
    have := (h.boundary hu b x).1
    omega
  rw [← d]
  obtain ⟨y,_,t⟩ := h.replace hu b.toBand x
  rw [y] at t
  exact ⟨t,h.edge hu b x⟩

variable [Finite I] [Nonempty I]

theorem core (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (gap : ∀ i, Gap (u i) k)
    (need : ∀ X, Partitioned X → Efficient u X → ∃ j, P j X ∧ ∃ i A, Claim u X k i j A) :
    ∃ r S, Core u k r S P := by
  classical
  by_contra n
  let test (r : ℕ) (j : I) (T : Set I) :=
    0 < r → Nat.card I * r + k + 1 ≤ Nat.card G → ¬ ∃ X, Row u k r T j X ∧ P j X
  have down r : ∀ j S T, T ⊆ S → test r j S → test r j T := by
    rintro j S T d h p q ⟨X,x,y⟩
    exact h p q ⟨X,x.mono d,y⟩
  have good r : ∀ S ⊆ (univ : Set I), S.Nonempty → ∃ j ∈ S, test r j S := by
    intro S _ d
    by_contra! h
    obtain ⟨j,v⟩ := d
    unfold test at h
    push Not at h
    obtain ⟨p,c,_⟩ := h j v
    exact n ⟨r,S,p,c,⟨j,v⟩,fun l e ↦ (h l e).2.2⟩
  choose w hw using fun r ↦ (Local.peel_iff _ (down r) univ).mp (good r)
  obtain ⟨v,b⟩ := exact_band hu gap
  let L := width G * 3
  let f t := w (t / L - k)
  obtain ⟨X,x⟩ := choice hu fun i ↦ refine_same (b.same i) f
  obtain ⟨j,d,i,A,g⟩ := need X x.part x.po
  have z := (g.edge hu b x).pos hu hk
  apply hw _ j (mem_univ _) z (g.room hu b.toBand x)
  refine ⟨X,(g.row hu b x).mono ?_,d⟩
  intro l e
  refine ⟨mem_univ _,?_⟩
  change w (L * ((X i).ncard + k) / L - k) j ≤ w (L * ((X i).ncard + k) / L - k) l at e
  rwa [Nat.mul_div_cancel_left _ (show 0 < L from b.scale),Nat.add_sub_cancel] at e

theorem every_core (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (gap : ∀ i, Gap (u i) k)
    (n : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ Every u X k) :
    ∃ r S, Core u k r S (fun _ _ ↦ True) := by
  refine core hu hk gap ?_
  intro X x p
  obtain ⟨i,j,A,h⟩ := not_not.mp (every_iff.not.mp (fun e ↦ n ⟨X,x,p,e⟩))
  exact ⟨j,trivial,i,A,h⟩

theorem uniform_core (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (gap : ∀ i, Gap (u i) k)
    (n : ¬ Solution u k) :
    ∃ r S, Core u k r S (fun j X ↦ Fails u X k (X j)) := by
  refine core hu hk gap ?_
  intro X x p
  obtain ⟨j,h⟩ := not_forall.mp (show ¬ UniformEF k u X from fun e ↦ n ⟨X,x,p,e⟩)
  have a : Fails u X k (X j) := h
  have z := fail_large hu a
  obtain ⟨D,d,v⟩ := exists_subset_card_eq z.le
  have e : ¬ Safe u X (X j \ D) := fun s ↦ h ⟨D,d,v.le,s⟩
  unfold Safe at e
  push Not at e
  obtain ⟨i,w⟩ := e
  exact ⟨j,a,i,_,sdiff_subset,by rw [← v]; exact ncard_sdiff_add_ncard_of_subset d,w⟩

end FairMany.Scale
