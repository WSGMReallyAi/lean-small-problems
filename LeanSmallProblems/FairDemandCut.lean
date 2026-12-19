module

public import LeanSmallProblems.FairCompensate

/-! When a claimant has a large current package we can pay for the
collisions in that very allocation, instead of using its failed row. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {Y : I → Set G} {k c b : ℕ} {A B : Set G} {i q : I} {x : G}

omit [Finite G] in
lemma Growing.Blocked.down {a : ℕ} (h : Blocked u i x c b) (le : a ≤ b) :
    Blocked u i x c a := by
  obtain ⟨j,d,P,Q,S,p,g,z,sz,m,n⟩ := h
  exact ⟨j,d,P,Q,S,p,g,z,by omega,m,n⟩

/-- Let q take A while i temporarily keeps the entire original package.
A successful repair would be a Pareto improvement. -/
theorem Growing.Claim.original (cl : Claim u Y k i q A)
    (hy : Feasible Y) (po : Efficient u Y)
    (room : c * A.ncard + b ≤ (Y q).ncard) :
    ∃ x ∈ A, Blocked u i x c b := by
  classical
  obtain ⟨d,sub,_,gain⟩ := cl
  let W l := if l = q then A else Y l
  have rest (l) (e : l ≠ q) : W l = Y l := ite_eq_right e
  have eq : W q = A := by simp [W]
  have free : Y q ⊆ Free W := by
    intro x a l p
    by_cases e : l = q
    · rw [e,eq] at p; exact d (hy (sub p) a)
    exact e (hy (by rwa [rest l e] at p : x ∈ Y l) a)
  have h : SharedAt i W A := by
    intro l m x a g e
    by_cases p : l = q
    · subst l; rw [eq] at a; rw [rest m e.symm] at g
      exact ⟨.inr (hy g (sub a)),a⟩
    rw [rest l p] at a
    by_cases z : m = q
    · subst m; rw [eq] at g
      exact ⟨.inl (hy a (sub g)),g⟩
    exact False.elim (e (hy a (by rwa [rest m z] at g)))
  rcases h.resolve (u := u) (room.trans (ncard_le_ncard free)) with ⟨X,hx,v,_⟩|t
  · have up (l) : u l (Y l) ≤ u l (W l) := by
      by_cases e : l = q
      · rw [e,eq]; exact gain.le
      rw [rest l e]
    have := (v q).trans (po X hx (fun l ↦ (up l).trans (v l)) q)
    rw [eq] at this
    exact False.elim (gain.not_ge this)
  exact t

/-- The first kind of conflict is at the owner. In the second kind a
claimant has one blocked good in B and a different one outside it. -/
def Boundary (u : I → Set G → R) (k : ℕ) (i : I) (B : Set G) : Set G :=
  {x ∈ B | Blocked u i x 1 (k - 1) ∨
    ∃ q, i ≠ q ∧ Blocked u q x 1 k ∧ ∃ y ∉ B, Blocked u q y 1 2}

variable [Finite I] [Nonempty I]

theorem necessary_boundary (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ ∃ i, Fails u Y k (Y i) ∧
      k < (Boundary u k i (Y i)).ncard := by
  obtain ⟨F,M,h,i,_,all⟩ := least_conflicts hu hk no
  let Y := M i
  let E := Boundary u k i (Y i)
  have row := h.row i
  refine ⟨Y,row.part,row.po,i,row.bad,?_⟩
  by_contra! small
  obtain ⟨q,A,cl,d⟩ := claim_avoiding row.bad small hu
  have miss (x) (p : x ∈ A) : x ∉ E := fun a ↦ disjoint_left.mp d p a
  have sub := cl.2.1
  by_cases room : 1 * A.ncard + (k - 1) ≤ (Y q).ncard
  · obtain ⟨x,p,g⟩ := cl.original row.part.1 row.po room
    exact miss x p ⟨sub p,.inl g⟩
  obtain ⟨_,⟨x,p,g⟩,_,out⟩ := all q A cl
  change ¬ 1 * A.ncard + (k - 1) ≤ (M i q).ncard at room
  obtain ⟨y,z,b⟩ := out 1 2 (by omega) le_rfl (by omega)
  exact miss x p.1 ⟨sub p.1,.inr ⟨q,cl.1,g,y,fun a ↦ cl.1 (row.part.1 a z.1),b⟩⟩

theorem boundary_bound (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (test : ∀ i B, k < B.ncard → (Boundary u k i B).ncard ≤ k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨Y,_,_,i,bad,large⟩ := necessary_boundary hu hk no
  exact large.not_ge (test i _ (fail_large hu bad))

/-- Public exceptions in H are unrestricted. Outside H the exceptional
goods can be different at every agent. -/
theorem sparse_conflicts (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (H : Set G) (size : H.ncard < k)
    (owner : ∀ i, {x | x ∉ H ∧ Blocked u i x 1 (k - 1)}.ncard ≤ 1)
    (other : ∀ q x, x ∉ H → Blocked u q x 1 k → ∀ y, Blocked u q y 1 2 → x = y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply boundary_bound hu hk
  intro i B _
  have sub : Boundary u k i B ⊆ H ∪ {x | x ∉ H ∧ Blocked u i x 1 (k - 1)} := by
    rintro x ⟨a,p⟩
    by_cases e : x ∈ H
    · exact .inl e
    rcases p with g|⟨q,_,g,y,b,t⟩
    · exact .inr ⟨e,g⟩
    exact False.elim (b (other q x e g y t ▸ a))
  exact (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    ((Nat.add_le_add_left (owner i) _).trans size))

/-- In particular, no restriction on the number of different
exceptional goods across the population. -/
theorem one_conflict (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (test : ∀ i, {x | Blocked u i x 1 (min (k - 1) 2)}.Subsingleton) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply sparse_conflicts hu hk ∅ (by simpa)
  · intro i
    exact ncard_le_one_iff_subsingleton.mpr fun _ a _ b ↦
      test i (a.2.down (min_le_left _ _)) (b.2.down (min_le_left _ _))
  exact fun q _ _ a _ b ↦ test q (a.down (by omega)) (b.down (min_le_right _ _))

end FairMany
