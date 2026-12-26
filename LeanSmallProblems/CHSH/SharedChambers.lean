module
public import LeanSmallProblems.CHSH.SharedElimination
public import LeanSmallProblems.CHSH.Shared

/-! # Simultaneous positive lifting on a finite partition of all right hand sides -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I J K : Type*}

def Within (s : Finset J) (x : J → ℝ) : Prop := ∀ j, j ∉ s → x j = 0

/-- Can the requested right hand side be produced on this support? -/
def Fills (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (s : Finset J) (b : I → ℝ) : Prop :=
  ∃ x : J → ℝ, 0 ≤ x ∧ Within s x ∧ A x = b

theorem support_prices [Fintype I] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (s : Finset J) :
    ∃ U : Finset (I → ℝ), ∀ b, Pass U b ↔ Fills A s b := by
  classical
  let E : J → J → ℝ := fun j : J => Pi.single j (1 : ℝ)
  obtain ⟨U, h⟩ := finite_eq_prices (fun j => A (E j)) s
  have coord (x : J → ℝ) (k : J) :
      (∑ j ∈ s, x j • E j) k = if k ∈ s then x k else 0 := by
    simp [Finset.sum_apply, E, Pi.single_apply, mul_ite]
  refine ⟨U, fun b => (h b).trans ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨∑ j ∈ s, x j • E j, fun k => ?_, fun k hk => ?_, by simp⟩
    · rw [coord]
      split
      · exact hx k
      · exact le_rfl
    · simp [coord, hk]
  · rintro ⟨x, hx, hs, rfl⟩
    have e : (∑ j ∈ s, x j • E j) = x := by
      ext k
      rw [coord]
      split
      · rfl
      · exact (hs k (by assumption)).symm
    refine ⟨x, hx, ?_⟩
    simpa only [map_sum, map_smul] using (congrArg A e).symm

variable [Fintype K]

/-- The support criterion only refers to feasibility. It does not choose a particular lift. -/
def CommonSupport (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → I → ℝ) : Prop :=
  ∀ s : Finset J, Fills A s (∑ k, p k) → ∀ k, Fills A s (p k)

universe v

/-- A finite test independent of the number of summands. -/
theorem finite_chambers [Fintype I] [Finite J] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) :
    ∃ T : Finset (I → ℝ), ∀ {L : Type v} [Fintype L] (p : L → I → ℝ),
      (∀ w ∈ T, (∀ k, w ⬝ᵥ p k ≤ 0) ∨ (∀ k, 0 ≤ w ⬝ᵥ p k)) → CommonSupport A p := by
  classical
  let := Fintype.ofFinite J
  choose U h using support_prices A
  refine ⟨univ.biUnion U, ?_⟩
  intro L _ p hp s hs k
  apply (h s _).mp
  intro w hw
  rcases hp w (mem_biUnion.mpr ⟨s, mem_univ _, hw⟩) with hn | hn
  · exact hn k
  · have e := (h s _).mpr hs w hw
    rw [dotProduct_sum] at e
    exact (single_le_sum (fun i _ => hn i) (mem_univ k)).trans e

/-- A nonnegative amount of a proposed lift can be removed until the full
amount is used or a support coordinate is exhausted. -/
theorem remove_step {s : Finset J} {x y : J → ℝ} {t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : Within s y) (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ t ∧ c • y ≤ x ∧ (c = t ∨ ∃ j ∈ s, (x - c • y) j = 0) := by
  classical
  let R := (s.filter fun j => 0 < y j).image fun j => x j / y j
  obtain ⟨c, hc, hm⟩ := exists_min_image (insert t R) id (insert_nonempty _ _)
  change ∀ c' ∈ insert t R, c ≤ c' at hm
  have le : c • y ≤ x := by
    intro j
    change c * y j ≤ x j
    rcases (show 0 ≤ y j from hy j).eq_or_lt with e | e
    · rw [← e, mul_zero]
      exact hx j
    · have hj : j ∈ s := by
        by_contra h
        exact e.ne' (hs j h)
      exact (le_div_iff₀ e).mp (hm _ (mem_insert_of_mem
        (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, e⟩, rfl⟩)))
  refine ⟨c, ?_, hm t (mem_insert_self _ _), le, ?_⟩
  · rcases mem_insert.mp hc with rfl | he
    · exact ht
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      exact div_nonneg (hx j) (hy j)
  · rcases mem_insert.mp hc with h | he
    · exact Or.inl h
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      obtain ⟨hj, e⟩ := mem_filter.mp hj
      exact Or.inr ⟨j, hj, sub_eq_zero.mpr (div_mul_cancel₀ _ e.ne').symm⟩

variable {A : (J → ℝ) →ₗ[ℝ] (I → ℝ)} {p : K → I → ℝ}

/-- Split the *given* nonnegative preimage into pieces. A homogeneous parameter
keeps the same support criterion valid through the induction. -/
theorem split_lift [Nonempty K] (h : CommonSupport A p) (s : Finset J)
    (x : J → ℝ) (t : ℝ) (hx : 0 ≤ x) (hs : Within s x) (ht : 0 ≤ t)
    (ha : A x = t • (∑ k, p k)) :
    ∃ f : K → J → ℝ, (∀ k, 0 ≤ f k ∧ A (f k) = t • p k) ∧ (∑ k, f k) = x := by
  classical
  induction s using Finset.strongInductionOn generalizing x t with
  | _ s ih =>
    have finish {y : J → ℝ} (hy : 0 ≤ y) (hy' : A y = (0 : I → ℝ)) :
        ∃ u : K → J → ℝ, (∀ k, 0 ≤ u k ∧ A (u k) = 0) ∧ (∑ k, u k) = y := by
      obtain ⟨k₀⟩ := ‹Nonempty K›
      refine ⟨fun k => if k = k₀ then y else 0, fun k => ?_, by simp⟩
      by_cases ek : k = k₀ <;> simp [ek, hy, hy']
    rcases ht.eq_or_lt with he | ht'
    · subst t
      rw [zero_smul] at ha
      simpa only [zero_smul] using finish hx ha
    have hf : Fills A s (∑ k, p k) := by
      refine ⟨t⁻¹ • x, smul_nonneg (by positivity) hx, fun j hj => ?_, ?_⟩
      · simp [hs j hj]
      · rw [map_smul, ha, inv_smul_smul₀ ht'.ne']
    choose f hpos hsub him using h s hf
    let y := ∑ k, f k
    have hy : 0 ≤ y := sum_nonneg fun k _ => hpos k
    have hy' : Within s y := by
      intro j hj
      simp [y, Finset.sum_apply, fun k => hsub k j hj]
    have hay : A y = ∑ k, p k := by simp [y, him]
    obtain ⟨c, hc, hct, hle, he⟩ := remove_step hx hy hy' ht
    let r := x - c • y
    have hr : 0 ≤ r := sub_nonneg.mpr hle
    have har : A r = (t - c) • (∑ k, p k) := by rw [map_sub, map_smul, hay, ha, sub_smul]
    have hr' : ∃ g : K → J → ℝ,
        (∀ k, 0 ≤ g k ∧ A (g k) = (t - c) • p k) ∧ (∑ k, g k) = r := by
      rcases he with he | ⟨j, hj, hj'⟩
      · rw [he, sub_self, zero_smul] at har
        simpa only [he, sub_self, zero_smul] using finish hr har
      · refine ih (s.erase j) (erase_ssubset hj) r (t-c) hr ?_ (sub_nonneg.mpr hct) har
        intro i hi
        by_cases e : i = j
        · subst i
          exact hj'
        · have hi' : i ∉ s := fun hsi => hi (mem_erase.mpr ⟨e, hsi⟩)
          simp [r, hs i hi', hy' i hi']
    obtain ⟨g, hg, hg'⟩ := hr'
    refine ⟨fun k => g k + c • f k, fun k => ⟨add_nonneg (hg k).1
      (smul_nonneg hc (hpos k)), ?_⟩, ?_⟩
    · rw [map_add, map_smul, him, (hg k).2, ← add_smul, sub_add_cancel]
    · rw [sum_add_distrib, hg', ← Finset.smul_sum]
      exact sub_add_cancel x (c • y)

theorem exact_split_iff [Finite J] [Nonempty K] :
    CommonSupport A p ↔ ∀ x : J → ℝ, 0 ≤ x → A x = ∑ k, p k →
      ∃ f : K → J → ℝ, (∀ k, 0 ≤ f k ∧ A (f k) = p k) ∧ (∑ k, f k) = x := by
  classical
  let := Fintype.ofFinite J
  constructor
  · intro h x hx ha
    simpa only [one_smul] using split_lift h univ x 1 hx
      (fun j hj => (hj (mem_univ j)).elim) zero_le_one (by simpa using ha)
  · rintro h s ⟨x, hx, hs, eq⟩ k
    obtain ⟨f, hf, e⟩ := h x hx eq
    refine ⟨f k, (hf k).1, fun j hj => ?_, (hf k).2⟩
    have hle : f k ≤ x := e ▸ single_le_sum (fun i _ => (hf i).1) (mem_univ k)
    exact le_antisymm ((hle j).trans (hs j hj).le) ((hf k).1 j)

/-- A fixed finite alphabet of signs suffices for every number of summands.
Membership in the same class includes ties with the nonpositive side. -/
theorem finite_codes [Finite I] [Finite J] (A : (J → ℝ) →ₗ[ℝ] (I → ℝ)) :
    ∃ (n : ℕ) (code : (I → ℝ) → Fin n),
      ∀ {L : Type v} [Fintype L] [Nonempty L] (b : L → I → ℝ),
      (∀ i j, code (b i) = code (b j)) →
      ∀ x : J → ℝ, 0 ≤ x → A x = ∑ i, b i →
        ∃ f : L → J → ℝ, (∀ i, 0 ≤ f i ∧ A (f i) = b i) ∧ (∑ i, f i) = x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨T, hT⟩ := finite_chambers.{v, _, _} A
  let g := fun b : I → ℝ => T.filter fun w => w ⬝ᵥ b ≤ 0
  let f : (I → ℝ) → ↥T.powerset := fun b =>
    ⟨g b, mem_powerset.mpr (filter_subset _ _)⟩
  let e := Fintype.equivFin ↥T.powerset
  refine ⟨_, e ∘ f, ?_⟩
  intro L _ _ b h
  apply exact_split_iff.mp
  apply hT
  intro w hw
  by_cases hn : ∀ i, w ⬝ᵥ b i ≤ 0
  · exact Or.inl hn
  · right
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    intro j
    have eq : g (b j) = g (b i) := congrArg Subtype.val (e.injective (h j i))
    by_contra! he
    have hm : w ∈ g (b j) := mem_filter.mpr ⟨hw, he.le⟩
    rw [eq] at hm
    exact hi.not_ge (mem_filter.mp hm).2

end CHSH.Quantum.Shared.Unified
