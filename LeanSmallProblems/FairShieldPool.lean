module

public import LeanSmallProblems.FairJointRegion

/-! A single stock of goods protects the same Pareto point against
arbitrarily many tests, even when their witnesses can change. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {k q L : ℕ} {V : Set G} {Z : I → Set G}

/-- An observer can only matter when their old bundle and the
remainder fit together. -/
def guards (u : I → Set G → R) (Z : I → Set G) (V : Set G) (L : ℕ) :=
  ∀ i A, A ⊆ V → A.ncard ≤ L → ∀ B : Set G, A.ncard + B.ncard ≤ L + 1 →
    u i (Z i) ≤ u i B → u i A ≤ u i B

/-- One and the same outcome for the entire family. -/
def universal (k : ℕ) (u : I → Set G → R) (Y : I → Set G) :=
  ∀ X, Feasible X → live X = univ → ∀ j O, ¬ Pass u X j O k →
    ∃ i ∈ O, u i (X i) < u i (Y i)

lemma universal.fair (a : universal k u Z) (x : Feasible Z) (l : live Z = univ) :
    UniformEF k u Z := by
  intro j
  have p : Pass u Z j univ k := by
    by_contra b
    obtain ⟨i,_,h⟩ := a Z x l j univ b
    exact h.false
  obtain ⟨D,d,c,b⟩ := p
  exact ⟨D,d,c,fun i ↦ b i trivial⟩

variable [Finite G] [Finite I]

theorem guards.hit (m : ∀ i, StrictMono (u i)) (h : guards u Z V L)
    (size : Nat.card G = Nat.card I + q) (cap : q + 1 ≤ k + L)
    {X Y : I → Set G} (up : ∀ i, u i (Z i) ≤ u i (Y i))
    (x : Feasible X) (l : live X = univ) (j : I) (O : Set I) (bad : ¬ Pass u X j O k)
    (big : k < (X j).ncard) (room : (X j).ncard - k ≤ (X j ∩ V).ncard) :
    ∃ i ∈ O, u i (X i) < u i (Y i) := by
  by_contra! miss
  obtain ⟨A,a,e⟩ := exists_subset_card_eq room
  have aj := a.trans inter_subset_left
  apply bad
  refine ⟨X j \ A,sdiff_subset,?_,fun i p ↦ ?_⟩
  · rw [ncard_sdiff aj,e]; omega
  apply ((m i).monotone (show X j \ (X j \ A) ⊆ A by grind)).trans
  by_cases ne : i = j
  · subst i; exact (m _).monotone aj
  have b := pair_size x l size ne
  have c := (ncard_pos (toFinite _)).mpr
    (show (X i).Nonempty from show i ∈ live X by rw [l]; trivial)
  exact h i A (a.trans inter_subset_right) (by omega) _ (by omega) ((up i).trans (miss i p))

theorem guards.protect (m : ∀ i, StrictMono (u i)) (h : guards u Z V L)
    (size : Nat.card G = Nat.card I + q) (cap : q + 1 ≤ k + L)
    (stock : Nat.card G ≤ V.ncard + k)
    {Y : I → Set G} (up : ∀ i, u i (Z i) ≤ u i (Y i)) : universal k u Y := by
  intro X x l j O bad
  have big : k < (X j).ncard := by
    by_contra! b
    exact bad ⟨_,Subset.rfl,b,fun i _ ↦ (m i).monotone (by simp)⟩
  have room : (X j).ncard - k ≤ (X j ∩ V).ncard := by
    have c := ncard_le_ncard (show X j \ V ⊆ Vᶜ from fun _ p ↦ p.2)
    rw [ncard_compl] at c
    have d := ncard_inter_add_ncard_sdiff_eq_ncard (X j) V
    omega
  exact h.hit m size cap up x l j O bad big room

theorem guards.solve [Nonempty I] (m : ∀ i, StrictMono (u i)) (h : guards u Z V L)
    (size : Nat.card G = Nat.card I + q) (cap : q + 1 ≤ k + L)
    (stock : Nat.card G ≤ V.ncard + k) (z : Feasible Z) (liveZ : live Z = univ) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ universal k u Y := by
  obtain ⟨Y,y,po,l,v⟩ := extend_face m z (by rw [liveZ]; exact univ_nonempty)
  have a := h.protect m size cap stock v
  exact ⟨Y,y,po,l.trans liveZ,a.fair y.1 (l.trans liveZ),a⟩

end FairMany.Atlas.Joint
