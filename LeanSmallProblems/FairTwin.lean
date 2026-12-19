module

public import LeanSmallProblems.FairConsensus

/-! A single failed owner with two disjoint alternatives to every trade.
Ranks of pairs can be arbitrary and need not represent preferences. -/

@[expose] public section
namespace FairMany
open Set Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k t : ℕ}

def Alternatives (u : I → Set G → R) (F : I → Set G) (t : ℕ)
    (i : I) (A C : Set G) :=
  i ∈ Raisable u F ∧ TwoParts t A C ∧ u i (F i) ≤ u i C ∧ u i C < u i A

omit [Nonempty I] in
lemma Growing.Claim.alternatives {Y F : I → Set G} {i q : I} {A : Set G}
    (cl : Claim u Y k i q A) (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (part : Partitioned Y) (pay : Paid u k Y)
    (base : Meets u F Y) (active : q ∈ Raisable u F) :
    Alternatives u F t q A (Y q) := by
  obtain ⟨ne,sub,sz,gain⟩ := cl
  have a : A.Nonempty := ne_empty_iff_nonempty.mp fun e ↦
    gain.not_ge ((hu q).monotone (by simp [e]))
  have c := pay.quota hu (quota_zero (hu q) hk)
  have := pay.bill_two hu hk part ne
  exact ⟨active,⟨a,(ncard_pos (by toFinite_tac)).mp c,
    disjoint_left.mpr (fun _ b d ↦ ne (part.1 (sub b) d)),by omega⟩,base q,gain⟩

/-- For a fixed owner and a fixed claim, X and Z are disjoint and
both pay at least as much as the entire trade, including all k goods. -/
def Twin (u : I → Set G → R) (w : I → Set G → Set G → L) (t : ℕ)
    (i q : I) (B A C : Set G) :=
  ∃ X Z, TwoParts t X Z ∧ w i X Z ≤ w q A C ∧ u i Z < u i X ∧
    (∀ P, P ⊂ B → u i P ≤ u i Z) ∧ u i ((B \ A) ∪ C) ≤ u i Z

/-- All claims in one PO allocation obey the test at once. -/
theorem uniform_twins (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (w : I → Set G → Set G → L)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ Paid u k Y ∧ ∃ i, Fails u Y k (Y i) ∧
      ∀ q A, Claim u Y k i q A → Twin u w t i q (Y i) A (Y q) := by
  classical
  by_contra! none
  let picks : FilterClaims I G := fun Y i q A ↦ ¬ Twin u w t i q (Y i) A (Y q)
  have avail : Available u k picks := fun Y hy po paid i b ↦ none Y hy po paid i b
  obtain ⟨F,ref,pay,⟨j,a⟩,rows⟩ := return_rows hu avail no
  let pool := {p : I × Set G × Set G | Alternatives u F t p.1 p.2.1 p.2.2}
  have non : pool.Nonempty := by
    obtain ⟨Y,hy,po,v,bad,_⟩ := rows j a
    obtain ⟨q,b,A,h,_⟩ := ref.next hu avail pay hy po v bad
    exact ⟨(q,A,Y q),h.alternatives hu hk m hy (pay.up v) v b⟩
  obtain ⟨⟨i,X,Z⟩,⟨rise,parts,high,gain⟩,mn⟩ := Set.Finite.exists_minimalFor
    (fun p : I × Set G × Set G ↦ w p.1 p.2.1 p.2.2) pool (by toFinite_tac) non
  obtain ⟨Y,hy,po,v,bad,_,top⟩ := rows i rise
  obtain ⟨q,b,A,h,skip⟩ := ref.next hu avail pay hy po v bad
  have place : (q,A,Y q) ∈ pool := h.alternatives hu hk m hy (pay.up v) v b
  exact skip ⟨X,Z,parts,le_of_not_gt (fun g ↦ g.not_ge (mn place g.le)),gain,
    fun P p ↦ (top P (.inl p)).trans high,
    (top _ (.inr ⟨q,A,h,skip,.inl rfl⟩)).trans high⟩

/-- One owner has two disjoint short packages, the weaker of which
beats or ties every proper subset and the whole bilateral return.
The ranking is arbitrary and can depend on the agent. -/
theorem agent_twin_test (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (w : I → Set G → Set G → L)
    (test : ∀ i q, i ≠ q → ∀ A C D X Z, TwoParts t A C → D.ncard = k → Disjoint A D → Disjoint D C →
      TwoParts t X Z → w i X Z ≤ w q A C → u i Z < u i X →
      (∀ P, P ⊂ A ∪ D → u i P ≤ u i Z) → u i Z < u i (D ∪ C)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨Y,hy,_,pay,i,bad,all⟩ := uniform_twins hu hk m w no
  obtain ⟨q,A,h⟩ := failed_claim hu bad
  obtain ⟨X,Z,parts,rank,gain,low,r⟩ := all q A h
  obtain ⟨ne,sub,sz,_⟩ := h
  have d : Disjoint (Y i) (Y q) := disjoint_left.mpr fun _ a b ↦ ne (hy.1 a b)
  have := pay.bill_two hu hk hy ne
  have := fail_large hu bad
  have := ncard_sdiff_add_ncard_of_subset sub
  have a : TwoParts t A (Y q) :=
    ⟨(ncard_pos (by toFinite_tac)).mp (by omega),
      (ncard_pos (by toFinite_tac)).mp (pay.quota hu (quota_zero (hu q) hk)),
      d.mono_left sub,by omega⟩
  exact (test i q ne A (Y q) (Y i \ A) X Z a (by omega)
    (disjoint_left.mpr fun _ x y ↦ y.2 x) (d.mono_left sdiff_subset) parts rank gain
    (by rwa [union_sdiff_cancel sub])).not_ge r

/-- The two largest margins may sum to 2k + 1. Only small
packages are tested even if the margins are different. -/
theorem variable_margin (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) {a : ℕ}
    (m : Nat.card G + 1 ≤ Nat.card I + k + 2 * a) (b : I → ℕ)
    (cap : ∀ i q, i ≠ q → b i + b q ≤ 2 * k + 1)
    (test : ∀ i X Y, X.ncard ≤ a → X.ncard + b i ≤ Y.ncard → u i X < u i Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  refine agent_twin_test hu hk m (fun i A C ↦ 2 * min A.ncard C.ncard + b i) ?_
  intro i q ne A C D X Z _ sz _ dc p le gain _
  have c := p.2.2.2
  have e := ncard_union_eq dc
  have := cap i q ne
  change 2 * min X.ncard Z.ncard + b i ≤ 2 * min A.ncard C.ncard + b q at le
  by_cases h : X.ncard ≤ Z.ncard
  · exact gain.trans (test i X _ (by omega) (by omega))
  exact test i Z _ (by omega) (by omega)

/-- Only packages of size at most a are tested. For arbitrary m,
a can be taken to be the total number of goods. -/
theorem size_margin (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) {a : ℕ}
    (m : Nat.card G + 1 ≤ Nat.card I + k + 2 * a)
    (test : ∀ i X Y, X.ncard ≤ a → X.ncard + k ≤ Y.ncard → u i X < u i Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  variable_margin hu hk m (fun _ ↦ k) (by intros; omega) test

/-- The exempt agent can have arbitrary strictly growing preferences. -/
theorem exempt_owner (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) {a : ℕ}
    (m : Nat.card G + 1 ≤ Nat.card I + k + 2 * a) (j : I)
    (test : ∀ i, i ≠ j → ∀ X Y, X.ncard ≤ a → k < Y.ncard → u i X < u i Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  refine agent_twin_test hu hk m (fun i _ _ ↦ if i = j then 1 else (0 : ℕ)) ?_
  intro i q ne A C D X Z ac sz _ dc p le gain _
  have off : i ≠ j := by
    rintro rfl
    simp [ne.symm] at le
  have := (ncard_pos (by toFinite_tac)).mpr ac.2.1
  have e := ncard_union_eq dc
  have c := p.2.2.2
  by_cases h : X.ncard ≤ Z.ncard
  · exact gain.trans (test i off X _ (by omega) (by omega))
  exact test i off Z _ (by omega) (by omega)

theorem ten_margin (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G ≤ Nat.card I + 10)
    (test : ∀ i X Y, X.ncard ≤ 3 → X.ncard + 5 ≤ Y.ncard → u i X < u i Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  size_margin (a := 3) hu (by omega) (by omega) test

end FairMany
