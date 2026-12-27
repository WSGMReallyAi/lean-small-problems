module
public import LeanSmallProblems.CHSH.GapTV

/-! # The optimized worst-cell variation on every restriction, including infinite ones -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

variable {X Y : Type*} {A : X → Type*} [∀ i, Fintype (A i)]

namespace Table
variable (P : Table X A)

def pull (f : Y → X) : Table Y (fun i => A (f i)) :=
  ⟨fun i => P.row (f i), P.r, P.s, fun i => P.left (f i), fun i => P.right (f i)⟩

def thresholds (P : Table X A) : Set ℝ :=
  {t | 0 ≤ t ∧ P.Feasible (fun _ => t) (fun _ => t)}

def fixedThresholds (P : Table X A) : Set ℝ :=
  {t | 0 ≤ t ∧ P.Exact (fun _ => t) (fun _ => t)}

def distance := sInf P.thresholds

def fixedDistance := sInf P.fixedThresholds

theorem thresholds_iff (t : ℝ) :
    t ∈ P.thresholds ↔ 0 ≤ t ∧ ∀ i j, P.g i j ≤ 4 * t := by
  change 0 ≤ t ∧ _ ↔ _
  apply and_congr_right
  intro ht
  rw [budgets _ (fun _ => ht) (fun _ => ht), Test]
  simp only [show t + t + (t + t) = 4 * t by ring]

theorem fixed_eq : P.fixedThresholds = P.thresholds := by
  ext t
  change 0 ≤ t ∧ _ ↔ 0 ≤ t ∧ _
  apply and_congr_right
  intro ht
  rw [fixed_budgets _ (fun _ => ht) (fun _ => ht), budgets _ (fun _ => ht) (fun _ => ht)]

theorem fixed_distance : P.fixedDistance = P.distance := by
  rw [fixedDistance, distance, fixed_eq]

theorem g_self (i : X) : P.g i i = 0 :=
  le_antisymm ((gap_le le_rfl).mpr (by simpa [p, q] using (P.row i).triangle))
    (gap_nonneg _ _ _ _)

theorem g_le_one (i j : X) : P.g i j ≤ 1 := by
  rw [g, gap_le zero_le_one]
  unfold p q
  constructor <;> linarith [(P.row i).triangle,(P.row j).triangle,
    (P.row i).p0,(P.row j).p0,(P.row i).q0,(P.row j).q0]

theorem small : (1/4 : ℝ) ∈ P.thresholds := by
  rw [thresholds_iff]
  exact ⟨by norm_num, fun i j => by linarith [P.g_le_one i j]⟩

theorem least : IsLeast P.thresholds P.distance := by
  have h : P.thresholds.Nonempty := ⟨_, P.small⟩
  have hb : 0 ≤ P.distance := le_csInf h fun _ ht => ht.1
  refine ⟨(P.thresholds_iff _).mpr ⟨hb, fun i j => ?_⟩, fun t ht =>
    csInf_le (show BddBelow P.thresholds from ⟨0, fun _ hh => hh.1⟩) ht⟩
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_csInf h
  intro t ht
  linarith [((P.thresholds_iff _).mp ht).2 i j]

theorem worst (t : ℝ) :
    P.distance ≤ t ↔ 0 ≤ t ∧ ∀ i j, P.g i j ≤ 4 * t := by
  constructor
  · intro h
    obtain ⟨h0,h1⟩ := (P.thresholds_iff _).mp P.least.1
    exact ⟨h0.trans h, fun i j => (h1 i j).trans (by linarith)⟩
  exact fun h => P.least.2 ((P.thresholds_iff _).mpr h)

theorem restriction (f : Y → X) (t : ℝ) :
    (P.pull f).distance ≤ t ↔ 0 ≤ t ∧ ∀ i j, P.g (f i) (f j) ≤ 4 * t :=
  (P.pull f).worst t

def pairRows (i j : X) := P.pull (fun b : Bool => if b then i else j)

theorem distance_pair (i j : X) : 4 * (P.pairRows i j).distance = P.g i j := by
  apply le_antisymm
  · have hg : 0 ≤ P.g i j := gap_nonneg _ _ _ _
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 4), pairRows, restriction]
    refine ⟨by positivity, fun a b => ?_⟩
    cases a <;> cases b <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, g_self,
        show P.g j i = P.g i j from gap_comm _ _ _ _] <;> linarith
  have h := ((P.pairRows i j).worst _).mp le_rfl
  exact h.2 true false

theorem by_pairs (f : Y → X) (t : ℝ) :
    (P.pull f).distance ≤ t ↔
      0 ≤ t ∧ ∀ i j, (P.pairRows (f i) (f j)).distance ≤ t := by
  rw [restriction]
  apply and_congr_right
  intro _
  simp_rw [← P.distance_pair, mul_le_mul_iff_of_pos_left (show (0:ℝ) < 4 by norm_num)]

end Table

end CHSH.Gap
