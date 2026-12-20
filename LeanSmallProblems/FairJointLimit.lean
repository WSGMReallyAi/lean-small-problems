module

public import LeanSmallProblems.FairJointCells

/-! Exact threshold for two tests, independent of the number of agents. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion

def bilateral (I G : Type*) (k : Bool → ℕ) :=
  ∀ (u : I → Set G → ℕ), (∀ i, StrictMono (u i)) →
    ∀ (X : Bool → I → Set G), (∀ t, Feasible (X t)) → (∀ t, live (X t) = univ) →
    ∀ (j : Bool → I) (O : Bool → Set I), (∀ t, ¬ Pass u (X t) (j t) (O t) (k t)) →
      raised univ O u (fun t i ↦ u i (X t i))

variable {I G : Type*} [Finite I] [Finite G] {k : Bool → ℕ} {q : ℕ}

theorem double_iff (n : 2 ≤ Nat.card I) (size : Nat.card G = Nat.card I + q)
    (hk : ∀ t, 0 < k t) :
    bilateral I G k ↔ q ≤ 2 * k true + 2 * k false + 1 := by
  classical
  refine ⟨fun h ↦ ?_,fun c _ m ↦ double m n size k hk c⟩
  by_contra! big
  let a := k true
  let b := k false
  change 2 * a + 2 * b + 1 < q at big
  let := Fintype.ofFinite I
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  obtain ⟨K,_,y⟩ := exists_subset_card_eq (s := (univ : Set G))
    (show q + 2 ≤ (univ : Set G).ncard by rw [ncard_univ]; omega)
  obtain ⟨B,bk,bn⟩ := exists_subset_card_eq (s := K) (show b + 2 ≤ K.ncard by omega)
  obtain ⟨P,pb,pn⟩ := exists_subset_card_eq (s := B) (show 1 ≤ B.ncard by omega)
  let A := K \ B
  have an : A.ncard = q - b := by unfold A; rw [ncard_sdiff bk]; omega
  obtain ⟨U,ua,un⟩ := exists_subset_card_eq (s := A) (show a + 1 ≤ A.ncard by omega)
  let D := P ∪ U
  let C := K \ D
  have dk : D ⊆ K := union_subset (pb.trans bk) (ua.trans sdiff_subset)
  have sep : Disjoint A B := disjoint_sdiff_left
  have dn : D.ncard = a + 2 := by
    rw [show D = P ∪ U from rfl,ncard_union_eq (sep.symm.mono pb ua)]; omega
  have cn : C.ncard = q - a := by unfold C; rw [ncard_sdiff dk]; omega
  have cd : Disjoint C D := disjoint_sdiff_left
  have l : a < A.ncard := by omega
  have r : b < C.ncard := by omega
  obtain ⟨X,x,v,xi,xj⟩ := prepared size ne l ((ncard_pos (toFinite _)).mp (by omega :
    0 < B.ncard)) sep (by omega)
  obtain ⟨Y,z,w,yj,yi⟩ := prepared size ne.symm r ((ncard_pos (toFinite _)).mp (by omega :
    0 < D.ncard)) cd (by omega)
  let u (t : I) := if t = i then value A B a else value C D b
  have m (t) : StrictMono (u t) := by unfold u; split <;> apply increasing
  have ui : u i = value A B a := by simp [u]
  have uj : u j = value C D b := by simp [u,ne.symm]
  let Z (t : Bool) := if t then X else Y
  let J (t : Bool) := if t then j else i
  let O (t : Bool) := if t then ({i} : Set I) else {j}
  have bad (t) : ¬ Pass u (Z t) (J t) (O t) (k t) := by
    cases t
    · exact fails uj cd r yj yi
    exact fails ui sep l xi xj
  obtain ⟨V,f,_,_,g⟩ := h u m Z (by rintro (_|_) <;> assumption)
    (by rintro (_|_) <;> assumption) J O bad
  have gi : value A B a B ≤ value A B a (V i) := by
    obtain ⟨t,e,s⟩ := g true
    change t = i at e
    subst t
    change u i (X i) < u i (V i) at s
    rw [xi,ui] at s
    exact s.le
  have gj : value C D b D ≤ value C D b (V j) := by
    obtain ⟨t,e,s⟩ := g false
    change t = j at e
    subst t
    change u j (Y j) < u j (V j) at s
    rw [yj,uj] at s
    exact s.le
  have h1 : B ∩ D = P := by unfold D; have := disjoint_left.mp sep; ext; grind
  have h2 : B ∩ C = B \ P := by unfold C D; have := disjoint_left.mp sep; ext; grind
  have h3 : A ∩ D = U := by unfold D; have := disjoint_left.mp sep; ext; grind
  have h4 : A ∩ C = A \ U := by unfold C D A at *; ext; grind
  apply conflict _ _ _ _ (above gi) (above gj)
    (disjoint_left.mpr fun _ s t ↦ ne (f.1 s t))
  · rw [h1,← ncard_pos (toFinite _),pn]; omega
  · rw [h2,ncard_sdiff pb]; omega
  · rw [h3,un]; omega
  rw [h4,ncard_sdiff ua]; omega

theorem two_iff (n : 2 ≤ Nat.card I) (size : Nat.card G = Nat.card I + q)
    {a : ℕ} (ha : 0 < a) : guarantee I G Bool a ↔ q ≤ 4 * a + 1 := by
  change bilateral I G (fun _ ↦ a) ↔ _
  rw [double_iff n size (fun _ ↦ ha)]
  omega

end FairMany.Atlas.Joint
