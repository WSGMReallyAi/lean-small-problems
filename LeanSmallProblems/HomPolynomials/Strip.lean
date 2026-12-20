module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-! # Rigid cuts through a strip with connected layers

The input to the counting argument is a binary side assignment, a bound on
the number of cut edges, and the cost of splitting a connected layer.
The cut itself need not be a clique.
-/

@[expose] public section
namespace HomStrip
open Finset

/-- Total changes on a rail with edges between levels 0 and m. -/
def changes (f : ℕ → Bool) (m : ℕ) : ℕ :=
  ∑ t ∈ range m, if f t = f (t + 1) then 0 else 1

private theorem steady (f : ℕ → Bool) (m : ℕ) (h : changes f m = 0) :
    ∀ a ≤ m, f a = f 0 := by
  intro a ha
  induction a with
  | zero => rfl
  | succ a ih =>
    have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h a
      (mem_range.mpr (by omega))
    have eq : f a = f (a + 1) := by simpa using b
    exact eq.symm.trans (ih (by omega))

private theorem ordered (f : ℕ → Bool) (m : ℕ) (h : changes f m ≤ 1)
    (start : f 0 = false) : ∀ a b, a ≤ b → b ≤ m → f a = true → f b = true := by
  induction m with
  | zero =>
    intro a b le hb
    rw [show a = b by omega]
    exact id
  | succ m ih =>
    rw [changes,sum_range_succ] at h
    change changes f m + _ ≤ 1 at h
    intro a b le hb ha
    by_cases eq : b = m + 1
    · subst b
      by_cases ea : a = m + 1
      · exact ea ▸ ha
      by_cases same : f m = f (m + 1)
      · rw [← same]
        exact ih (by omega) a m (by omega) le_rfl ha
      simp [same] at h
      have := steady f m (by omega) a (by omega)
      simp [ha,start] at this
    exact ih (by omega) a b le (by omega) ha

/-- A cut crossing each of g rails, using at most g edges, cannot split a
layer. Along each rail its side assignment is monotone. -/
theorem straight {I : Type*} [Fintype I] (x : I → ℕ → Bool) (m lateral : ℕ)
    (start : ∀ i, x i 0 = false) (finish : ∀ i, x i m = true)
    (budget : (∑ i, changes (x i) m) + lateral ≤ Fintype.card I)
    (connected : ∀ a ≤ m, ∀ i j, x i a ≠ x j a → 0 < lateral) :
    lateral = 0 ∧ ∀ a b, a ≤ b → b ≤ m → ∀ i j, x i a = true → x j b = true := by
  have each (i : I) : 1 ≤ changes (x i) m := by
    by_contra! h
    have eq := steady (x i) m (by omega) m le_rfl
    simp [finish,start] at eq
  have lb : Fintype.card I ≤ ∑ i, changes (x i) m := by
    simpa using sum_le_sum (s := univ) (fun i _ => each i)
  have lat : lateral = 0 := by omega
  refine ⟨lat,fun a b ab bm i j hi => ?_⟩
  have one : changes (x i) m ≤ 1 := by
    by_contra! gt
    have lt := sum_lt_sum (s := univ) (fun k _ => each k) ⟨i,mem_univ i,gt⟩
    simp at lt
    omega
  have h := ordered (x i) m one (start i) a b ab bm hi
  by_contra hn
  exact (connected b bm i j (fun eq => hn (eq.symm.trans h))).ne' lat

/-- Two incomparable cuts must have a second boundary on each side of
the first one. A bounded span confines the entire second boundary. -/
theorem confined {D h m : ℕ} (low : D < h) (high : h + 1 + D < m)
    (boundary : ℕ → Prop)
    (span : ∀ i j, boundary i → boundary j → i ≤ j + D)
    (left : ∃ i, boundary i ∧ i ≤ h)
    (right : ∃ j, boundary j ∧ h < j) :
    ∀ k, boundary k → 0 < k ∧ k < m := by
  obtain ⟨i,hi,ih⟩ := left
  obtain ⟨j,hj,jh⟩ := right
  intro k hk
  have := span k i hk hi
  have := span j k hj hk
  omega

/-- If the entry-side statistic agrees, incomparability would require
a backward change. The outer-side hypotheses are only needed in that case. -/
theorem unique {I : Type*} [Fintype I] (x : I → ℕ → Bool) (h m lateral : ℕ)
    (budget : (∑ i, changes (x i) m) + lateral ≤ Fintype.card I)
    (connected : ∀ a ≤ m, ∀ i j, x i a ≠ x j a → 0 < lateral)
    (cross : (¬ ∀ a ≤ m, ∀ i, x i a = decide (h < a)) →
      (∀ i, x i 0 = false) ∧ (∀ i, x i m = true) ∧
      ∃ a b, a ≤ h ∧ h < b ∧ b ≤ m ∧ ∃ i j, x i a = true ∧ x j b = false) :
    ∀ a ≤ m, ∀ i, x i a = decide (h < a) := by
  by_contra hn
  obtain ⟨s,f,a,b,ah,hb,bm,i,j,ai,bj⟩ := cross hn
  have ht := (straight x m lateral s f budget connected).2 a b (by omega) bm i j ai
  simp [bj] at ht

end HomStrip
