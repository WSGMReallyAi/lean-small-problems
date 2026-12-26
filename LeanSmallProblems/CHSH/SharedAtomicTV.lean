module
public import LeanSmallProblems.CHSH.SharedChambers

/-! # One partition for every hidden distribution and every coordinatewise total variation budget -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Unified

variable {I Z K : Type*}

/-- Columns of M are the deterministic replies of the partner. Extra rows
can monitor marginal or other linear readouts. -/
abbrev Ledger (Z I : Type*) := Z ⊕ (I ⊕ I)

def stock (x : Ledger Z I → ℝ) (z : Z) := x (.inl z)
def debt (x : Ledger Z I → ℝ) (i : I) := x (.inr (.inl i))
def extra (x : Ledger Z I → ℝ) (i : I) := x (.inr (.inr i))

def account (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) : (Ledger Z I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x := M (stock x) + debt x - extra x
  map_add' x y := by
    have hx : stock (x+y) = stock x + stock y := rfl
    have hy : debt (x+y) = debt x + debt y := rfl
    have hz : extra (x+y) = extra x + extra y := rfl
    rw [hx, hy, hz, map_add]
    abel
  map_smul' t x := by
    have hx : stock (t • x) = t • stock x := rfl
    have hy : debt (t • x) = t • debt x := rfl
    have hz : extra (t • x) = t • extra x := rfl
    rw [hx, hy, hz, map_smul, RingHom.id_apply, smul_sub, smul_add]

/-- A given hidden subdistribution and the canonical positive and negative errors. -/
def book (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (q : Z → ℝ) : Ledger Z I → ℝ :=
  Sum.elim q (Sum.elim (fun i => max (b i - M q i) 0) (fun i => max (M q i - b i) 0))

variable {M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)}

theorem book_nonneg (b : I → ℝ) {q : Z → ℝ} (hq : 0 ≤ q) : 0 ≤ book M b q := by
  rintro (z | i | i)
  · exact hq z
  · exact le_max_right _ _
  · exact le_max_right _ _

theorem account_book (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (q : Z → ℝ) :
    account M (book M b q) = b := by
  ext i
  change M q i + max (b i - M q i) 0 - max (M q i - b i) 0 = b i
  rcases le_total (b i) (M q i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem book_total (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) (b : I → ℝ) (q : Z → ℝ) (i : I) :
    debt (book M b q) i + extra (book M b q) i = |b i - M q i| := by
  change max (b i - M q i) 0 + max (M q i - b i) 0 = _
  rcases le_total (b i) (M q i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), add_zero]

variable [Fintype K]

/-- Every coordinate of the original absolute error is split exactly. -/
def NoCancellation (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → I → ℝ) : Prop :=
  ∀ q : Z → ℝ, 0 ≤ q → ∃ r : K → Z → ℝ, (∀ k, 0 ≤ r k) ∧ (∑ k, r k) = q ∧
    ∀ i, (∑ k, |p k i - M (r k) i|) = |(∑ k, p k) i - M q i|

theorem book_split {p : K → I → ℝ} (h : ∀ x : Ledger Z I → ℝ, 0 ≤ x →
    account M x = ∑ k, p k → ∃ f : K → Ledger Z I → ℝ,
    (∀ k, 0 ≤ f k ∧ account M (f k) = p k) ∧ (∑ k, f k) = x) :
    NoCancellation M p := by
  intro q hq
  obtain ⟨f, hf, he⟩ := h _ (book_nonneg _ hq) (account_book M (∑ k, p k) q)
  have hs : (∑ k, stock (f k)) = q := by
    ext z
    have eq := congrFun he (.inl z)
    simpa [stock, Finset.sum_apply, book] using eq
  refine ⟨fun k => stock (f k), fun k z => (hf k).1 (.inl z), hs, fun i => ?_⟩
  apply le_antisymm
  · rw [← book_total, ← he]
    change _ ≤ (∑ k, f k) (.inr (.inl i)) + (∑ k, f k) (.inr (.inr i))
    simp only [Finset.sum_apply, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have eq := congrFun (hf k).2 i
    change M (stock (f k)) i + f k (.inr (.inl i)) - f k (.inr (.inr i)) = p k i at eq
    have hd : 0 ≤ f k (.inr (.inl i)) := (hf k).1 _
    have hs' : 0 ≤ f k (.inr (.inr i)) := (hf k).1 _
    exact abs_le.mpr (by constructor <;> linarith)
  · rw [← hs, map_sum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _

universe v

/-- The alphabet of codes is chosen before the number of answers, probabilities,
hidden masses and error tolerances. No rank or nondegeneracy is assumed. -/
theorem atomic_codes [Finite I] [Finite Z] (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) :
    ∃ (n : ℕ) (code : (I → ℝ) → Fin n),
      ∀ {L : Type v} [Fintype L] [Nonempty L] (p : L → I → ℝ),
        (∀ i j, code (p i) = code (p j)) → NoCancellation M p := by
  obtain ⟨n, code, hc⟩ := finite_codes.{v, _, _} (account M)
  refine ⟨n, code, ?_⟩
  intro L _ _ p hp
  exact book_split (hc p hp)

theorem merge_lower (M : (Z → ℝ) →ₗ[ℝ] (I → ℝ)) (p : K → I → ℝ)
    (r : K → Z → ℝ) (i : I) :
    |(∑ k, p k) i - M (∑ k, r k) i| ≤ ∑ k, |p k i - M (r k) i| := by
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- An exact two-way condition with the original hidden mass q held fixed.
All costs can be required at once and may even vanish. -/
theorem merged_feasible_iff {p : K → I → ℝ} (hp : NoCancellation M p)
    (q : Z → ℝ) (E : I → ℝ) :
    (0 ≤ q ∧ ∀ i, |(∑ k, p k) i - M q i| ≤ E i) ↔
    ∃ r : K → Z → ℝ, (∀ k, 0 ≤ r k) ∧ (∑ k, r k) = q ∧
      ∀ i, (∑ k, |p k i - M (r k) i|) ≤ E i := by
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨r, hr, ht, eq⟩ := hp q hq
    exact ⟨r, hr, ht, fun i => (eq i).le.trans (he i)⟩
  · rintro ⟨r, hr, rfl, he⟩
    exact ⟨sum_nonneg fun i _ => hr i, fun i => (merge_lower M p r i).trans (he i)⟩

/-- All groups are lifted with one shared distribution, with equality of
the full vector of costs before any subsequent optimization. -/
theorem menu_lift {B : K → Type*} [∀ k, Fintype (B k)] (p : ∀ k, B k → I → ℝ)
    (h : ∀ k, NoCancellation M (p k)) (q : K → Z → ℝ) (hq : ∀ k, 0 ≤ q k) :
    ∃ r : ∀ k, B k → Z → ℝ, (∀ k b, 0 ≤ r k b) ∧
      (∑ k, ∑ b, r k b) = (∑ k, q k) ∧
      ∀ i, (∑ k, ∑ b, |p k b i - M (r k b) i|) =
        ∑ k, |(∑ b, p k b) i - M (q k) i| := by
  choose r hr hq' he using fun k => h k (q k) (hq k)
  exact ⟨r, hr, sum_congr rfl (fun k _ => hq' k), fun i => sum_congr rfl fun k _ => he k i⟩

end CHSH.Quantum.Shared.Unified
