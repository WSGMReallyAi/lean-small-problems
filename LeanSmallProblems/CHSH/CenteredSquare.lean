module
public import LeanSmallProblems.CHSH.CenteredScores

/-! # Exact mass of a common quadrant allocation with any finite demands -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

inductive Axis where
  | m
  | x
  | y
  deriving DecidableEq

open Axis

abbrev Point := Axis → ℝ

def point (a b c : ℝ) : Point
  | m => a
  | x => b
  | y => c

/-- Homogenized unit square. The mass is coordinate m. -/
structure Square (p : Point) : Prop where
  x0 : 0 ≤ p x
  y0 : 0 ≤ p y
  x1 : p x ≤ p m
  y1 : p y ≤ p m

variable {I : Type*}

theorem Square.nonneg {p : Point} (h : Square p) : 0 ≤ p m := h.x0.trans h.x1

theorem Square.add {p q : Point} (hp : Square p) (hq : Square q) : Square (p + q) :=
  ⟨add_nonneg hp.x0 hq.x0, add_nonneg hp.y0 hq.y0,
    add_le_add hp.x1 hq.x1, add_le_add hp.y1 hq.y1⟩

theorem square_zero : Square 0 := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem square_sum (s : Finset I) (p : I → Point) (hs : ∀ i ∈ s, Square (p i)) :
    Square (∑ i ∈ s, p i) := by
  constructor <;> simp only [Finset.sum_apply]
  · exact sum_nonneg fun i hi => (hs i hi).x0
  · exact sum_nonneg fun i hi => (hs i hi).y0
  · exact sum_le_sum fun i hi => (hs i hi).x1
  exact sum_le_sum fun i hi => (hs i hi).y1

/-- The coordinates of nonnegative masses on the four deterministic rays,
in the order plus, minus, pivot letter, other letter. -/
def corners (p n f g : ℝ) : Point := point (p + n + f + g) (p + g) (p + f)

theorem corners_iff (q : Point) : Square q ↔
    ∃ p n f g : ℝ, 0 ≤ p ∧ 0 ≤ n ∧ 0 ≤ f ∧ 0 ≤ g ∧ corners p n f g = q := by
  constructor
  · intro h
    let p := min (q x) (q y)
    have hx := h.x0
    have hy := h.y0
    have hX := h.x1
    have hY := h.y1
    refine ⟨p, q m - q x - q y + p, q y - p, q x - p,
      le_min hx hy, ?_, sub_nonneg.mpr (min_le_right _ _),
      sub_nonneg.mpr (min_le_left _ _), ?_⟩
    · unfold p; grind
    funext i
    cases i <;> simp only [corners, point] <;> ring
  rintro ⟨p,n,f,g,hp,hn,hf,hg,rfl⟩
  constructor <;> simp only [corners, point] <;> linarith

variable [Fintype I]

def peak (g : I → ℝ) :=
  (insert 0 (univ.image g)).max' (insert_nonempty _ _)

theorem peak_le (g : I → ℝ) {b : ℝ} (h : 0 ≤ b) (hg : ∀ i, g i ≤ b) : peak g ≤ b := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hi
  · exact h
  obtain ⟨i,-,rfl⟩ := mem_image.mp hi
  exact hg i

theorem peak_nonneg (g : I → ℝ) : 0 ≤ peak g :=
  le_max' _ _ (mem_insert_self _ _)

theorem le_peak (g : I → ℝ) (i : I) : g i ≤ peak g :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))

def cost (d : I → Point) : ℝ :=
  max (peak (fun i => d i x) + peak (fun i => d i m - d i x))
      (peak (fun i => d i y) + peak (fun i => d i m - d i y))

theorem cost_nonneg (d : I → Point) : 0 ≤ cost d :=
  (add_nonneg (peak_nonneg _) (peak_nonneg _)).trans (le_max_left _ _)

/-- Same common state for every row, with the calibration row included. -/
def Covers (d : I → Point) (q : Point) : Prop :=
  Square q ∧ ∀ i, Square (q - d i)

theorem Covers.lower {d : I → Point} {q : Point} (h : Covers d q) :
    cost d ≤ q m := by
  refine max_le ?_ ?_
  · apply le_trans (b := q x + (q m - q x)) _ (by linarith)
    refine add_le_add (peak_le _ h.1.x0 fun i => ?_)
      (peak_le _ (sub_nonneg.mpr h.1.x1) fun i => ?_)
    · exact sub_nonneg.mp (h.2 i).x0
    have hi := (h.2 i).x1
    simp only [Pi.sub_apply] at hi
    linarith
  apply le_trans (b := q y + (q m - q y)) _ (by linarith)
  refine add_le_add (peak_le _ h.1.y0 fun i => ?_)
    (peak_le _ (sub_nonneg.mpr h.1.y1) fun i => ?_)
  · exact sub_nonneg.mp (h.2 i).y0
  have hi := (h.2 i).y1
  simp only [Pi.sub_apply] at hi
  linarith

def reservoir (d : I → Point) (t : ℝ) : Point :=
  point t (peak fun i => d i x) (peak fun i => d i y)

theorem reservoir_covers (d : I → Point) {t : ℝ} (ht : cost d ≤ t) :
    Covers d (reservoir d t) := by
  have ⟨hx,hy⟩ := max_le_iff.mp ht
  constructor
  · refine ⟨peak_nonneg _, peak_nonneg _, ?_, ?_⟩
    · exact (le_add_of_nonneg_right (peak_nonneg _)).trans hx
    exact (le_add_of_nonneg_right (peak_nonneg _)).trans hy
  intro i
  refine ⟨sub_nonneg.mpr (le_peak (fun k => d k x) i),
    sub_nonneg.mpr (le_peak (fun k => d k y) i), ?_, ?_⟩ <;>
    simp only [Pi.sub_apply, reservoir, point]
  · linarith only [hx, le_peak (fun k => d k m - d k x) i]
  linarith only [hy, le_peak (fun k => d k m - d k y) i]

theorem cost_iff (d : I → Point) (t : ℝ) :
    cost d ≤ t ↔ ∃ q : Point, q m = t ∧ Covers d q := by
  constructor
  · exact fun h => ⟨_, rfl, reservoir_covers d h⟩
  rintro ⟨q,rfl,h⟩
  exact h.lower

end CHSH.Centered
