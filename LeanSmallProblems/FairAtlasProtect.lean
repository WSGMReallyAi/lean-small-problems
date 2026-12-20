module

public import LeanSmallProblems.FairAtlasCount
public import LeanSmallProblems.FairAtlasFailure
public import LeanSmallProblems.FairAtlasExtreme

/-! Joint improvement from disjoint deletion witnesses on different Pareto outcomes. -/
@[expose] public section
namespace FairMany.Atlas
open Set

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {D : I → Set G}
  [Finite I] [Finite G] {q k : ℕ}

/-- An arbitrary number of additional participants, an arbitrary set of
starting points, and different strict comparisons at each point. -/
theorem protect (m : ∀ i, StrictMono (u i)) {S : Set I} (s : S.Nonempty)
    (o : I → I → Set G) (d : Feasible D) (sub : live D ⊆ S)
    (cap : used D + (S \ live D).ncard ≤ Nat.card G)
    (gain : ∀ i ∈ live D, u i (o i i) < u i (D i)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = S ∧
      ∀ i ∈ live D, u i (o i i) < u i (Y i) := by
  obtain ⟨Y,y,p,l,a⟩ := (project m s sub (fun i ↦ u i (D i))).mpr
    ⟨D,d,rfl,cap,fun _ _ ↦ le_rfl⟩
  exact ⟨Y,y,p,l,fun i b ↦ (gain i b).trans_le (a i b)⟩

lemma used_le (d : Feasible D) {c : ℕ} (a : ∀ i ∈ live D, (D i).ncard ≤ c) :
    used D ≤ (live D).ncard * c := by
  classical
  let := Fintype.ofFinite I
  have b (i) : (D i).ncard ≤ if i ∈ live D then c else 0 := by
    by_cases t : i ∈ live D
    · simpa [t] using a i t
    simp [absent D t,t]
  have e : Finset.univ.filter (· ∈ live D) = (live D).toFinset := by ext; simp
  have r := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ b i
  rw [d.sum_sizes,← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul] at r
  simpa only [used,ncard_eq_toFinset_card'] using r

variable [Nonempty I]

/-- When there are q extra items, each deletion witness costs at most
q - k additional items beyond one slot per participant. -/
theorem residual (m : ∀ i, StrictMono (u i)) (size : Nat.card G = Nat.card I + q)
    (o : I → I → Set G) (d : Feasible D)
    (budget : (live D).ncard * (q - k) ≤ q)
    (witness : ∀ i ∈ live D, Feasible (o i) ∧ live (o i) = univ ∧
      u i (o i i) < u i (D i) ∧ ∃ j A, A ⊆ o i j ∧ A.ncard = k ∧ D i = o i j \ A) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ i ∈ live D, u i (o i i) < u i (Y i) := by
  have room : 0 < Nat.card I := Nat.card_pos
  have b (i) (s : i ∈ live D) : (D i).ncard ≤ q - k + 1 := by
    obtain ⟨x,l,_,j,A,a,e,r⟩ := witness i s
    have f := capacity x (i := j) (by rw [l]; trivial)
    rw [l,ncard_univ] at f
    rw [r,ncard_sdiff a,e]
    omega
  have c := used_le d b
  rw [Nat.mul_add,Nat.mul_one] at c
  apply protect m univ_nonempty o d (subset_univ _) _ (fun i s ↦ (witness i s).2.2.1)
  rw [ncard_sdiff (subset_univ _),ncard_univ]
  have := ncard_le_card (live D)
  omega

theorem two (m : ∀ i, StrictMono (u i)) (size : Nat.card G = Nat.card I + q)
    (bound : q ≤ 2 * k) (o : I → I → Set G) (d : Feasible D)
    (pair : (live D).ncard ≤ 2)
    (witness : ∀ i ∈ live D, Feasible (o i) ∧ live (o i) = univ ∧
      u i (o i i) < u i (D i) ∧ ∃ j A, A ⊆ o i j ∧ A.ncard = k ∧ D i = o i j \ A) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧
      ∀ i ∈ live D, u i (o i i) < u i (Y i) :=
  residual m size o d ((Nat.mul_le_mul_right (q - k) pair).trans (by omega)) witness

end FairMany.Atlas
