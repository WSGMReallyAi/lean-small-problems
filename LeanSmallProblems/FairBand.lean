module

public import LeanSmallProblems.FairTwin

/-! Independent preferences inside a band of sizes. Even outside
the band, inversions are allowed on a personal intersecting family. -/

@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] {u : I → Set G → R}
  {k t : ℕ} {A C D X Z : Set G}

def Inversion (v : Set G → R) (k : ℕ) (X : Set G) :=
  ∃ Y, X.ncard + k ≤ Y.ncard + 1 ∧ v Y < v X

/-- Beat both alternatives by looking at just one target. The larger
of the two available sizes is at least k + max (|A| - 1) |C|. -/
private lemma targets (hk : 0 < k) (sz : D.ncard = k)
    (ad : Disjoint A D) (dc : Disjoint D C)
    {v : Set G → R} (low : ∀ P, P ⊂ A ∪ D → v P ≤ v Z) (trade : v (D ∪ C) ≤ v Z) :
    ∃ Y, max (A.ncard - 1) C.ncard + k ≤ Y.ncard ∧ v Y ≤ v Z := by
  by_cases e : A.ncard - 1 ≤ C.ncard
  · exact ⟨D ∪ C,by rw [ncard_union_eq dc]; omega,trade⟩
  obtain ⟨x,a⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (by omega)
  have b : x ∈ A ∪ D := .inr a
  exact ⟨(A ∪ D) \ {x},by rw [ncard_sdiff_singleton_of_mem b,ncard_union_eq ad]; omega,
    low _ ⟨sdiff_subset,fun s ↦ (s b).2 rfl⟩⟩

private lemma inverted_pair {b : ℕ} (hk : 0 < k)
    {v : Set G → R} (hv : StrictMono v)
    (rank : max (X.ncard - 1) Z.ncard + b ≤ max (A.ncard - 1) C.ncard + k)
    (sz : D.ncard = k) (ad : Disjoint A D) (dc : Disjoint D C)
    (gain : v Z < v X) (low : ∀ P, P ⊂ A ∪ D → v P ≤ v Z)
    (trade : v (D ∪ C) ≤ v Z) :
    Inversion v b X ∧ Inversion v b Z := by
  obtain ⟨Y,bound,h⟩ := targets hk sz ad dc low trade
  obtain ⟨x,a⟩ := (ncard_pos (s := Y) (by toFinite_tac)).mp (by omega)
  exact ⟨⟨Y,by omega,h.trans_lt gain⟩,⟨Y \ {x},by rw [ncard_sdiff_singleton_of_mem a]; omega,
    (hv (show Y \ {x} ⊂ Y from ⟨sdiff_subset,fun s ↦ (s a).2 rfl⟩)).trans_le h⟩⟩

variable [Finite I] [Nonempty I]

/-- Different thresholds can be pooled. The proof uses only the two
distinct people participating in a claim. -/
theorem variable_inversions (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t) (b : I → ℕ)
    (cap : ∀ i q, i ≠ q → b i + b q ≤ 2 * k + 1)
    (test : ∀ i X Z, TwoParts t X Z → Inversion (u i) (b i) X → ¬ Inversion (u i) (b i) Z) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply agent_twin_test hu hk m (fun i A C ↦ 2 * max (A.ncard - 1) C.ncard + b i)
  intro i q ne A C D X Z _ sz ad dc parts rank gain low
  by_contra! trade
  have := cap i q ne
  change 2 * max (X.ncard - 1) Z.ncard + b i ≤ 2 * max (A.ncard - 1) C.ncard + b q at rank
  obtain ⟨x,z⟩ := inverted_pair (b := b i) hk (hu i) (by omega) sz ad dc gain low trade
  exact test i X Z parts x z

/-- Only pairs of exceptions whose combined size is small enough to
coexist with k retained goods and n - 2 other agents are tested. -/
theorem intersecting_inversions (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G + 1 ≤ Nat.card I + k + t)
    (test : ∀ i X Z, TwoParts t X Z → Inversion (u i) k X → ¬ Inversion (u i) k Z) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  variable_inversions hu hk m (fun _ ↦ k) (by intros; omega) test

/-- No bound on n or m. Changes in ranking inside the size band may
be arbitrary, and the exceptional family need not have a common item. -/
theorem personal_band (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (E : I → Set (Set G))
    (meet : ∀ i, ∀ X ∈ E i, ∀ Z ∈ E i, (X ∩ Z).Nonempty)
    (test : ∀ i X, X ∉ E i → ∀ Y, X.ncard + k ≤ Y.ncard + 1 → u i X ≤ u i Y) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  have mem (i) (X) (h : Inversion (u i) k X) : X ∈ E i := by
    obtain ⟨Y,b,g⟩ := h
    exact by_contradiction fun e ↦ g.not_ge (test i X e Y b)
  apply intersecting_inversions (t := Nat.card G + 1) hu hk (by omega)
  intro i X Z p x z
  obtain ⟨_,a,b⟩ := meet i X (mem i X x) Z (mem i Z z)
  exact disjoint_left.mp p.2.2.1 a b

theorem ten_inversions (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G ≤ Nat.card I + 10)
    (test : ∀ i X Z, TwoParts 6 X Z → Inversion (u i) 5 X → ¬ Inversion (u i) 5 Z) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  intersecting_inversions hu (by omega) (by omega) test

end FairMany
