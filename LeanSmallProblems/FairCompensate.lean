module

public import LeanSmallProblems.FairConflict

/-! Compare an incoming claim with the actual failed package of its
claimant. The smallest failed row supplies one bound for every claim. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {F Y : I → Set G} {M : I → I → Set G} {k c b : ℕ}
  {P A : Set G} {i q : I}

theorem Growing.OwnerRow.block_high (row : OwnerRow u k F i 1 Y)
    (hc : 0 < c) (hb : 1 ≤ b) (room : c * P.ncard + b ≤ (Y i).ncard)
    (gain : u i (F i) < u i P) :
    ∃ x ∈ P \ Y i, Blocked u i x c b := by
  rcases install_or_block (u := u) row.part.1 hc room with ⟨X,⟨h,s,v⟩,g⟩|e
  · exact False.elim (gain.not_ge (g.trans (row.limit X ⟨h,hb.trans s,v⟩)))
  exact e

theorem Growing.OwnerRow.block_weak (row : OwnerRow u k F i 1 Y)
    (hu : ∀ l, StrictMono (u l)) (hc : 0 < c) (hb : 2 ≤ b)
    (room : c * P.ncard + b ≤ (Y i).ncard)
    (pay : u i (F i) ≤ u i P) :
    ∃ x ∈ P \ Y i, Blocked u i x c b := by
  rcases install_or_block (u := u) row.part.1 hc room with ⟨X,⟨h,s,v⟩,g⟩|e
  · exact False.elim ((row.strict hu h (hb.trans s) v).not_ge (pay.trans g))
  exact e

/-- Both packages come from the same claim. A collision in the first
package needs one spare good, in the second it needs two. -/
theorem Growing.Schedule.blocks (h : Schedule u k F M) (hu : ∀ l, StrictMono (u l))
    (cl : Claim u (M i) k i q A) :
    (∀ c b : ℕ, 0 < c → 1 ≤ b → c * A.ncard + b ≤ (M q q).ncard →
      ∃ x ∈ A \ M q q, Blocked u q x c b) ∧
    (∀ c b : ℕ, 0 < c → 2 ≤ b → c * (M i q).ncard + b ≤ (M q q).ncard →
      ∃ x ∈ M i q \ M q q, Blocked u q x c b) :=
  ⟨fun _ _ a b r ↦ (h.row q).block_high a b r (((h.row i).base q).trans_lt cl.2.2.2),
    fun _ _ a b r ↦ (h.row q).block_weak hu a b r ((h.row i).base q)⟩

variable [Finite I] [Nonempty I]

/-- One row works simultaneously for every residual, every claimant
and every compensation rate. -/
theorem least_conflicts (hu : ∀ l, StrictMono (u l)) (hk : 0 < k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F M, Schedule u k F M ∧ ∃ i, (∀ q, (M i i).ncard ≤ (M q q).ncard) ∧
      ∀ q A, Claim u (M i) k i q A →
        A.ncard + (M i q).ncard + k + Nat.card I ≤ Nat.card G + 2 ∧
        (∃ x ∈ A \ M q q, Blocked u q x 1 k) ∧
        (∀ c b : ℕ, 0 < c → 1 ≤ b → c * A.ncard + b ≤ k + A.ncard →
          ∃ x ∈ A \ M q q, Blocked u q x c b) ∧
        (∀ c b : ℕ, 0 < c → 2 ≤ b → c * (M i q).ncard + b ≤ k + A.ncard →
          ∃ x ∈ M i q \ M q q, Blocked u q x c b) := by
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  obtain ⟨i,_,mn⟩ := Set.Finite.exists_minimalFor (fun j ↦ (M j j).ncard)
    univ (by toFinite_tac) univ_nonempty
  have small (q) : (M i i).ncard ≤ (M q q).ncard :=
    le_of_not_gt fun g ↦ g.not_ge (mn (mem_univ q) g.le)
  have paid : Paid u k (M i) := fun q ↦ ⟨M q q,fail_large hu (h.row q).bad,
    fun D d ↦ ((h.row q).pieces d).trans ((h.row i).base q)⟩
  refine ⟨F,M,h,i,small,?_⟩
  intro q A cl
  obtain ⟨x,z⟩ := h.blocks hu cl
  have := paid.bill_two hu hk (h.row i).part cl.1
  have := cl.2.2.1
  have := small q
  exact ⟨by omega,x 1 k (by omega) hk (by omega),
    fun c b a v r ↦ x c b a v (by omega),fun c b a v r ↦ z c b a v (by omega)⟩

/-- Up to k completely uncontrolled goods. The compensating agent,
and the fresh substitute, may both depend on the two entire bundles. -/
theorem single_compensation (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    {H : Set G} (size : H.ncard ≤ k) (h : Substitutes u H 1 k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,M,s,i,_,all⟩ := least_conflicts hu hk no
  obtain ⟨q,A,cl,avoid⟩ := claim_avoiding (s.row i).bad size hu
  obtain ⟨x,a,g⟩ := (all q A cl).2.1
  exact disjoint_left.mp avoid a.1 (g.mem h)

end FairMany
