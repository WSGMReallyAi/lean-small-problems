module

public import LeanSmallProblems.FairScaleExact
public import LeanSmallProblems.FairCeilingPrice

/-! A single critical size. All agents reach the value of their best
r-set. All strict claimants hold exactly r goods and must themselves
have a genuine tie. -/
@[expose] public section
namespace FairMany.Scale
open Set Growing Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {v : I → Set G → ℕ} {f : ℕ → I → ℕ} {L k r : ℕ}
  {X : I → Set G} {i j : I} {A B C : Set G}

def Layer (w : Set G → R) (k r : ℕ) (B : Set G) :=
  B.ncard = k + r + 1 ∧ ∀ z ∈ B, TiedLow w k (B \ {z})

def Bottom (u : I → Set G → R) (X : I → Set G) (r : ℕ) :=
  ∀ l, ∀ D : Set G, D.ncard ≤ r → u l D ≤ u l (X l)

structure Edge (u : I → Set G → R) (X : I → Set G) (k r : ℕ) (i j : I) (A : Set G) :
    Prop extends Claim u X k i j A where
  ne : i ≠ j
  size : (X i).ncard = r
  paid : TiedHigh (u i) k (X i)
  left : TiedLow (u j) k ((X i ∪ X j) \ A)

variable [Finite G]

lemma Claim.edge (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Exact u v L k) (x : Choice u (refineAt v f) X) :
    Edge u X k (X i).ncard i j A := by
  obtain ⟨h,t,_⟩ := g.replace hu b.toBand x
  refine ⟨g,g.ne hu,rfl,b.high i _ h,b.low j _ ?_⟩
  have c := ncard_sdiff_add_ncard_of_subset (g.sub.trans (subset_union_right (s := X i)))
  rw [ncard_union_eq (disjoint_left.mpr fun _ a d ↦ g.ne hu (x.part.1 a d))] at c
  rw [t,h,show ((X i ∪ X j) \ A).ncard = (X i).ncard + k by have := g.count; omega]

lemma Edge.pos (e : Edge u X k r i j A) (hu : ∀ i, StrictMono (u i))
    (hk : 0 < k) : 0 < r := by
  obtain ⟨D,d,t⟩ := e.paid
  rw [← e.size]
  apply (ncard_pos (by toFinite_tac)).mpr
  by_contra! a
  rw [a,ncard_empty] at d
  have s : D.Nonempty := (ncard_pos (by toFinite_tac)).mp (by omega)
  exact (hu i (empty_ssubset.mpr s)).ne (a ▸ t : u i ∅ = u i D)

lemma Claim.boundary (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Exact u v L k) (x : Choice u (refineAt v f) X) :
    Layer (u j) k (X i).ncard (X j) := by
  have d := g.size hu b.toBand x
  have c := g.count
  refine ⟨by omega,fun z h ↦ b.low j _ ?_⟩
  rw [g.layer hu b.toBand x z h,ncard_sdiff_singleton_of_mem h,
    show (X j).ncard - 1 = (X i).ncard + k by omega]

lemma Claim.minimum (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) (l : I) :
    L * ((X i).ncard + k) ≤ v l (X l) := by
  obtain ⟨z,e⟩ := g.live hu
  have h : X j \ {z} ⊂ X j := ⟨sdiff_subset,fun w ↦ (w (g.sub e)).2 rfl⟩
  rw [← g.layer hu b x z (g.sub e)]
  by_cases d : l = j
  · subst l
    exact ((b.same j).strict (hu j) h).le
  exact (compare (x.off hu d h)).1

lemma Claim.bottom (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) :
    Bottom u X (X i).ncard := by
  intro l D d
  apply (b.same _ _ _).mpr
  exact ((b.range l D).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right d k))).trans
    (g.minimum hu b x l)

variable [Finite I]

lemma Claim.room (g : Claim u X k i j A) (hu : ∀ i, StrictMono (u i))
    (b : Band u v L k) (x : Choice u (refineAt v f) X) :
    Nat.card I * (X i).ncard + k + 1 ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite I
  have a (l) : (X i).ncard ≤ (X l).ncard := by
    have d := (g.minimum hu b x l).trans (b.range l (X l)).2
    have c : (X i).ncard + k ≤ (X l).ncard + k := Nat.le_of_mul_le_mul_left d b.scale
    omega
  let p l := (X i).ncard + if l = j then k + 1 else 0
  have h (l) : p l ≤ (X l).ncard := by
    by_cases e : l = j
    · subst l
      simp only [p,ite_true]
      have := g.size hu b x
      have := g.count
      omega
    simpa [p,e] using a l
  have w := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge) x.part.1 h
    Finset.univ univ (fun _ _ ↦ subset_univ _)
  simpa [p,Finset.sum_add_distrib,← Nat.card_eq_fintype_card,add_assoc] using w

end FairMany.Scale
