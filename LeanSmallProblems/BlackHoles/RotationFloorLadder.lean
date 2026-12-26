module
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-! # Mass sets for finite finiteStepses and infinite staircases

The analytic inputs are coverage of each open band and exclusion at the
endpoints. No closure operation on the set of regular masses is used.
-/
@[expose] public section
noncomputable section
namespace RotationFloorLadder
open Set

variable {w : ℕ → ℝ} {S : Set ℝ} {a : ℝ} {n : ℕ}

/-- Zero is the constant branch. The i+1 branch has both bounds strict. -/
def Bands (w : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  Ioi (w 0) ∪ {x | ∃ i < n, x ∈ Ioo (w (i+1)) (w i)}

theorem avoid (h : StrictAnti w) (n i : ℕ) : w i ∉ Bands w n := by
  rintro (h0 | ⟨j,_,lo,hi⟩)
  · exact not_lt_of_ge (h.antitone (Nat.zero_le i)) h0
  · rcases le_or_gt i j with e | e
    · exact hi.not_ge (h.antitone e)
    · exact lo.not_ge (h.antitone e)

theorem finiteSteps (h : StrictAnti w) (n : ℕ) :
    Ioi (w n) \ Bands w n = w '' Iio n := by
  induction n with
  | zero =>
    ext x
    simp [Bands]
  | succ n ih =>
    ext x
    constructor
    · rintro ⟨hx,miss⟩
      change w (n+1) < x at hx
      rcases lt_trichotomy x (w n) with lo | rfl | hi
      · exact (miss (Or.inr ⟨n,Nat.lt_succ_self n,hx,lo⟩)).elim
      · exact ⟨n,Nat.lt_succ_self n,rfl⟩
      · have p : x ∈ Ioi (w n) \ Bands w n := by
          refine ⟨hi,?_⟩
          rintro (k | ⟨i,lt,e⟩)
          · exact miss (Or.inl k)
          · exact miss (Or.inr ⟨i,Nat.lt_succ_of_lt lt,e⟩)
        rw [ih] at p
        obtain ⟨i,lt,rfl⟩ := p
        exact ⟨i,Nat.lt_succ_of_lt lt,rfl⟩
    · rintro ⟨i,lt,rfl⟩
      exact ⟨h lt,avoid h _ _⟩

theorem finiteStepsCount (h : StrictAnti w) (n : ℕ) :
    (Ioi (w n) \ Bands w n).ncard = n := by
  rw [finiteSteps h, ncard_image_of_injective _ h.injective]
  simp [← Finset.coe_range]

theorem removeFirst (h : StrictAnti w) (n : ℕ) :
    Ioi (w (n+1)) \ (Bands w (n+1) ∪ {w 0}) =
      (fun i => w (i+1)) '' Iio n := by
  rw [← sdiff_sdiff, finiteSteps h]
  ext x
  constructor
  · rintro ⟨⟨i,lt,rfl⟩,ne⟩
    cases i with
    | zero => exact (ne rfl).elim
    | succ j => exact ⟨j,Nat.lt_of_succ_lt_succ lt,rfl⟩
  · rintro ⟨i,lt,rfl⟩
    exact ⟨⟨i+1,Nat.succ_lt_succ lt,rfl⟩,(h (Nat.succ_pos i)).ne⟩

theorem tailAnti (h : StrictAnti w) : StrictAnti (fun i => w (i+1)) :=
  fun _ _ e => h (Nat.succ_lt_succ e)

theorem regularCount (h : StrictAnti w) (n : ℕ) :
    (Ioi (w (n+1)) \ (Bands w (n+1) ∪ {w 0})).ncard = n := by
  rw [removeFirst h, ncard_image_of_injective _ (tailAnti h).injective]
  simp [← Finset.coe_range]

theorem infiniteSteps (h : StrictAnti w) (low : ∀ n, a ≤ w n)
    (approx : ∀ x > a, ∃ n, w n < x) :
    Ioi a \ (⋃ n, Bands w n) = range w := by
  ext x
  constructor
  · rintro ⟨lo,miss⟩
    obtain ⟨n,lt⟩ := approx x lo
    have p : x ∈ Ioi (w n) \ Bands w n := ⟨lt,fun hx => miss (mem_iUnion.mpr ⟨n,hx⟩)⟩
    rw [finiteSteps h] at p
    exact image_subset_range _ _ p
  · rintro ⟨i,rfl⟩
    refine ⟨(low (i+1)).trans_lt (h (Nat.lt_succ_self i)),?_⟩
    exact fun hx => (mem_iUnion.mp hx).elim fun n hn => avoid h n i hn

theorem infiniteRegular (h : StrictAnti w) (low : ∀ n, a ≤ w n)
    (approx : ∀ x > a, ∃ n, w n < x) :
    Ioi a \ ((⋃ n, Bands w n) ∪ {w 0}) = range (fun i => w (i+1)) := by
  rw [← sdiff_sdiff, infiniteSteps h low approx]
  ext x
  constructor
  · rintro ⟨⟨i,rfl⟩,ne⟩
    cases i with
    | zero => exact (ne rfl).elim
    | succ j => exact ⟨j,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i+1,rfl⟩,(h (Nat.succ_pos i)).ne⟩

theorem tailInfinite (h : StrictAnti w) :
    (range (fun i => w (i+1))).Infinite ∧ (range (fun i => w (i+1))).Countable :=
  ⟨infinite_range_of_injective (tailAnti h).injective,countable_range _⟩

end RotationFloorLadder
