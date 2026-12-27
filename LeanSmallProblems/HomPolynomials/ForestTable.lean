module
public import LeanSmallProblems.HomPolynomials.SpanRecord
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Two counting bounds for successive compression of a bipartite table

A parent of smaller height suffices to encode all the labels outside a
released class. Inside a linear subspace, a bound on occurrences per row
controls the number of columns, including repeats.
-/

@[expose] public section
noncomputable section
namespace HomForestTable
open Finset Module

variable {ι α : Type*}

/-- A forest code determines its labeling. Edges can have different lists. -/
theorem recover {roots : Finset ι} {p : ι → ι} {h : ι → ℕ}
    (down : ∀ i, i ∉ roots → h (p i) < h i)
    {f g : ι → α} (agree : ∀ i ∈ roots, f i = g i)
    (step : ∀ i, i ∉ roots → f (p i) = g (p i) → f i = g i) :
    f = g := by
  suffices ∀ n, ∀ i, h i < n → f i = g i by
    exact funext fun i => this _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    intro i hi
    by_cases e : i ∈ roots
    · exact agree i e
    exact step i e (ih _ (lt_of_lt_of_le (down i e) (Nat.le_of_lt_succ hi)))

/-- One unrestricted color per root. At each other vertex the parent's
color restricts the choice to a list of at most B colors. -/
theorem forest_bound [Fintype ι] [Fintype α] (S : Finset (ι → α))
    (roots : Finset ι) (p : ι → ι) (h : ι → ℕ)
    (down : ∀ i, i ∉ roots → h (p i) < h i)
    (next : ι → α → Finset α) (B : ℕ)
    (cap : ∀ i a, (next i a).card ≤ B)
    (legal : ∀ f ∈ S, ∀ i, i ∉ roots → f i ∈ next i (f (p i))) :
    S.card ≤ Fintype.card α ^ roots.card * B ^ (Fintype.card ι - roots.card) := by
  classical
  let T := univ \ roots
  let code (f : S) (i : ↥T) : Fin B :=
    Fin.castLE (cap i (f.val (p i))) ((next i (f.val (p i))).equivFin
      ⟨f.val i, legal f f.property i (mem_sdiff.mp i.property).2⟩)
  let E (f : S) : (↥roots → α) × (↥T → Fin B) := (fun i => f.val i, code f)
  have inj : Function.Injective E := by
    intro f g eq
    apply Subtype.ext
    refine recover (p := p) (h := h) down (fun i hi =>
      congrFun (congrArg Prod.fst eq) ⟨i,hi⟩) ?_
    intro i hi parent
    let j : ↥T := ⟨i,mem_sdiff.mpr ⟨mem_univ i,hi⟩⟩
    have same : code f j = code g j := congrFun (congrArg Prod.snd eq) j
    have decode (u : S) :
        ∀ x : α, x = u.val (p i) →
        ∃ y : ↥(next i x), y.val = u.val i ∧
          ((next i x).equivFin y).val = (code u j).val := by
      intro x hx
      subst x
      exact ⟨⟨_,legal u u.property i hi⟩, rfl, rfl⟩
    obtain ⟨a,ha,ea⟩ := decode f _ rfl
    obtain ⟨b,hb,eb⟩ := decode g _ parent
    have e : a = b := (next i _).equivFin.injective
      (Fin.ext (ea.trans ((congrArg Fin.val same).trans eb.symm)))
    exact ha.symm.trans ((congrArg Subtype.val e).trans hb)
  have size : T.card = Fintype.card ι - roots.card :=
    card_sdiff_of_subset (subset_univ roots)
  simpa [Fintype.card_fun, size] using Fintype.card_le_of_injective E inj

/-- A bucket of L vertices has at most L * D distinct neighboring
colors, irrespective of the edge multiplicities. -/
theorem bucket_bound [DecidableEq α] (s : Finset ι) (N : ι → Finset α)
    {L D : ℕ} (small : s.card ≤ L) (cap : ∀ i ∈ s, (N i).card ≤ D) :
    (s.biUnion N).card ≤ L * D := by
  calc
    _ ≤ ∑ i ∈ s, (N i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, D := sum_le_sum cap
    _ ≤ L * D := by simpa using Nat.mul_le_mul_right D small

/-- Each nonzero column in the subspace meets one of the separating
coordinates. Different occurrences are different indices in s. -/
theorem inside_bound {K : Type*} [Field K] [DecidableEq K] {R : Type*}
    (s : Finset ι) (A : ι → R → K)
    (W : Submodule K (R → K)) [FiniteDimensional K W]
    (live : ∀ j ∈ s, A j ≠ 0) (inside : ∀ j ∈ s, A j ∈ W)
    {B : ℕ} (cap : ∀ i, (s.filter fun j => A j i ≠ 0).card ≤ B) :
    s.card ≤ finrank K W * B := by
  classical
  obtain ⟨I,size,sep⟩ := HomSpanRecord.exists_rows W
  let N := fun i => s.filter fun j => A j i ≠ 0
  have cov : s ⊆ I.biUnion N := by
    intro j hj
    by_contra bad
    apply live j hj
    refine sep _ (inside j hj) 0 W.zero_mem ?_
    intro i hi
    by_contra ne
    exact bad (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,ne⟩⟩)
  exact (card_le_card cov).trans (bucket_bound I N size.le fun i _ => cap i)

/-- Iterating the compression with bounded occupancies: splitting each
nonempty class into pieces of size L uses at most one rounding label
per original class. -/
theorem split_cost (s : Finset ι) (m : ι → ℕ) {L : ℕ} (pos : 0 < L) :
    (∑ i ∈ s, (m i + L - 1) / L) ≤ s.card + (∑ i ∈ s, m i) / L := by
  have aux : (∑ i ∈ s, m i / L) ≤ (∑ i ∈ s, m i) / L := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.div_mul_le_self _ _
  calc
    _ ≤ ∑ i ∈ s, (1 + m i / L) := by
      apply sum_le_sum
      intro i _
      have h := Nat.div_le_div_right (Nat.sub_le (m i + L) 1) (c := L)
      simpa [Nat.add_div_right _ pos, Nat.add_comm 1] using h
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left aux s.card

/-- A nonzero record survives some refinement when each old realization
has the same total number of refinements. The multiplicity of a given
new record can depend on the old realization. -/
theorem refine_record {K : Type*} [Field K] [CharZero K]
    (s : Finset ι) (t : Finset α) (w : ι → K) (count : ι → α → ℕ)
    {m : ℕ} (pos : 0 < m) (size : ∀ i ∈ s, ∑ a ∈ t, count i a = m)
    (live : ∑ i ∈ s, w i ≠ 0) :
    ∃ a ∈ t, ∑ i ∈ s, (count i a : K) * w i ≠ 0 := by
  by_contra! h
  have eq : (∑ a ∈ t, ∑ i ∈ s, (count i a : K) * w i) = 0 := sum_eq_zero h
  rw [sum_comm] at eq
  have each (i) (hi : i ∈ s) :
      (∑ a ∈ t, (count i a : K) * w i) = (m : K) * w i := by
    rw [← sum_mul, ← Nat.cast_sum, size i hi]
  rw [sum_congr rfl each, ← mul_sum] at eq
  exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') live eq

/-- If all special colors are used, and only exceptional vertices can use
them, maximality forces a bijection. No exceptional vertex can be left
in a regular color. -/
theorem exceptional {S : Finset ι} {T : Finset α} (f : ι → α)
    (used : ∀ a ∈ T, ∃ i ∈ S, f i = a) (size : S.card ≤ T.card) :
    Set.BijOn f (S : Set ι) (T : Set α) := by
  classical
  have sub : T ⊆ S.image f :=
    fun a ha => mem_image.mpr (used a ha)
  have same : T = S.image f :=
    eq_of_subset_of_card_le sub (card_image_le.trans size)
  have inj : Set.InjOn f (S : Set ι) :=
    card_image_iff.mp (le_antisymm card_image_le (by rw [← same]; exact size))
  exact ⟨fun i hi => same.symm ▸ (mem_image_of_mem f hi : f i ∈ S.image f),inj,
    fun a ha => used a ha⟩

end HomForestTable
