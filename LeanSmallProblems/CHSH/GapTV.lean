module
public import LeanSmallProblems.CHSH.GapLocal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Sharp simultaneous TV budgets for arbitrary row sets and finite answer sets -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

variable {X : Type*} {A : X → Type*} [∀ i, Fintype (A i)]

/-- Four times the pair TV distance, as proved below. -/
def gap (p q : X → ℝ) (i j : X) :=
  max 0 (max (p i + q j - 1) (p j + q i - 1))

theorem gap_le {p q : X → ℝ} {i j : X} {B : ℝ} (hB : 0 ≤ B) :
    gap p q i j ≤ B ↔ p i + q j ≤ B + 1 ∧ p j + q i ≤ B + 1 := by
  simp [gap, max_le_iff, hB]

theorem gap_comm (p q : X → ℝ) (i j : X) : gap p q i j = gap p q j i := by
  unfold gap
  rw [max_comm (p i + q j - 1)]

theorem gap_nonneg (p q : X → ℝ) (i j : X) : 0 ≤ gap p q i j := le_max_left _ _

structure Table (X : Type*) (A : X → Type*) [∀ i, Fintype (A i)] where
  row : ∀ i, Row (A i)
  r : ℝ
  s : ℝ
  left : ∀ i, (row i).R = r
  right : ∀ i, (row i).S = s

namespace Table
variable (P : Table X A)

def p (i : X) := (P.row i).p
def q (i : X) := (P.row i).q
def g := gap P.p P.q

def Local : Prop := ∃ t, ∀ i, (P.row i).Fits t

def Feasible (b c : X → ℝ) : Prop :=
  ∃ Q : Table X A, Q.Local ∧ ∀ i, (P.row i).Close (Q.row i) (b i) (c i)

def Exact (b c : X → ℝ) : Prop :=
  ∃ Q : Table X A, Q.Local ∧ ∀ i, (P.row i).Fixed (Q.row i) ∧
    (P.row i).Close (Q.row i) (b i) (c i)

def Test (b c : X → ℝ) := ∀ i j, P.g i j ≤ b i + c i + (b j + c j)

theorem local_le (h : P.Local) (i j : X) : P.p i + P.q j ≤ 1 := by
  obtain ⟨t,ht⟩ := h
  have h1 := ((P.row i).fits_iff _).mp (ht i)
  have h2 := ((P.row j).fits_iff _).mp (ht j)
  unfold p q
  linarith only [h1.1,h2.2,P.left i,P.right i,P.left j,P.right j,
    (P.row i).low_eq,(P.row j).high_eq]

variable {b c : X → ℝ}

theorem test_of_feasible (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : P.Feasible b c) : P.Test b c := by
  obtain ⟨Q,hQ,hv⟩ := h
  have le (i j : X) : P.p i + P.q j ≤ b i + c i + (b j + c j) + 1 := by
    have e := Q.local_le hQ i j
    unfold p q at *
    linarith only [e,(P.row i).p_bound _ (hv i),(P.row j).q_bound _ (hv j)]
  intro i j
  apply (gap_le (add_nonneg (add_nonneg (hb i) (hc i)) (add_nonneg (hb j) (hc j)))).mpr
  exact ⟨le i j, by rw [add_comm (b i + c i)]; exact le j i⟩

theorem intervals (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (h : P.Test b c) :
    ∃ t, ∀ i, (P.row i).Bounds t ∧ 2 * ((P.row i).low - t) ≤ b i + c i ∧
      2 * (t - (P.row i).high) ≤ b i + c i := by
  rcases isEmpty_or_nonempty X with hn | hn
  · exact ⟨0, fun i => (hn.false i).elim⟩
  let f (i : X) := max (max 0 (P.r + P.s - 1)) ((P.row i).low - (b i + c i) / 2)
  let w (i : X) := min (min P.r P.s) ((P.row i).high + (b i + c i) / 2)
  have hw (i j : X) : f i ≤ w j := by
    have hui := (P.row i).outer
    have huj := (P.row j).outer
    have u := (gap_le (add_nonneg (add_nonneg (hb i) (hc i))
      (add_nonneg (hb j) (hc j)))).mp (h i j)
    unfold p q at u
    have pair : (P.row i).low - (b i + c i) / 2 ≤ (P.row j).high + (b j + c j) / 2 := by
      linarith only [u.1, P.left i,P.left j,P.right i,P.right j,
        (P.row i).low_eq,(P.row j).high_eq]
    unfold f w
    have h1 := (P.row i).low_le_high
    have h2 := (P.row j).low_le_high
    simp only [P.left, P.right] at hui huj
    simp only [max_le_iff, le_min_iff]
    repeat' apply And.intro
    all_goals linarith [hb i,hc i,hb j,hc j]
  refine ⟨sSup (Set.range f), fun i => ?_⟩
  have hlow : f i ≤ sSup (Set.range f) :=
    le_csSup ⟨w i, Set.forall_mem_range.mpr (fun j => hw j i)⟩ (Set.mem_range_self i)
  have hhigh : sSup (Set.range f) ≤ w i :=
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (hw · i))
  simp only [f, max_le_iff] at hlow
  simp only [w, le_min_iff] at hhigh
  rw [Row.Bounds, P.left, P.right]
  exact ⟨⟨hlow.1.1,hlow.1.2,hhigh.1⟩, by linarith, by linarith⟩

theorem exact_of_test (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : P.Test b c) : P.Exact b c := by
  obtain ⟨t,ht⟩ := P.intervals hb hc h
  choose Q hQ hclose hfit using fun i => (P.row i).restore (hb i) (hc i)
    (ht i).1 (ht i).2.1 (ht i).2.2
  exact ⟨⟨Q, P.r, P.s, fun i => (hQ i).2.1.symm.trans (P.left i),
    fun i => (hQ i).2.2.symm.trans (P.right i)⟩, ⟨t,hfit⟩, fun i => ⟨hQ i,hclose i⟩⟩

theorem fixed_free (h : P.Exact b c) : P.Feasible b c := by
  obtain ⟨Q,hQ,he⟩ := h
  exact ⟨Q,hQ,fun i => (he i).2⟩

theorem budgets (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    P.Feasible b c ↔ P.Test b c :=
  ⟨P.test_of_feasible hb hc,fun h => P.fixed_free (P.exact_of_test hb hc h)⟩

theorem fixed_budgets (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    P.Exact b c ↔ P.Test b c :=
  ⟨fun h => P.test_of_feasible hb hc (P.fixed_free h), P.exact_of_test hb hc⟩

end Table

end CHSH.Gap
