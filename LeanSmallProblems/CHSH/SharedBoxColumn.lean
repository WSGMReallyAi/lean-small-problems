module
public import LeanSmallProblems.CHSH.SharedBoxInterval

/-! # A binary answer against any finite alphabet

Each column is specified by a marginal v, a signed binary mass p and a
set of good letters S. The column theorem optimizes the signed mass on S,
including a lift realizing it on all individual letters. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BoxPrice

def peak (L a b p : ℝ) : ℝ :=
  min (a + 1 - L) (min (p + 1 - b) ((1 + p + a - b) / 2))

theorem peak_bound {L a b p Y : ℝ}
    (h : gap (-b) a Y + gap (b - L) (L - a) (p - Y) ≤ 1 - L) :
    Y ≤ peak L a b p := by
  have h1 : Y - a ≤ gap (-b) a Y := le_max_of_le_right (le_max_right _ _)
  have h2 : b - L - (p - Y) ≤ gap (b - L) (L - a) (p - Y) :=
    le_max_of_le_right (le_max_left _ _)
  exact le_min (by linarith [gap_nonneg (b - L) (L - a) (p - Y)])
    (le_min (by linarith [gap_nonneg (-b) a Y]) (by linarith))

theorem peak_ok {L a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hal : a ≤ L)
    (hbl : b ≤ L) (hu : L ≤ 1) (hp : |p| ≤ 1) :
    gap (-b) a (peak L a b p) + gap (b - L) (L - a) (p - peak L a b p) ≤ 1 - L := by
  obtain ⟨hl,hr⟩ := abs_le.mp hp
  have h := le_min_iff.mp (show peak L a b p ≤ _ from le_rfl)
  obtain ⟨h1,h2⟩ := h
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  simp only [gap, max_add, add_max, max_le_iff]
  have h5 : -b - (1 - L) ≤ peak L a b p := by
    simp only [peak, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h6 : p + a - 1 ≤ peak L a b p := by
    simp only [peak, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h7 : (p + a - b - 1) / 2 ≤ peak L a b p := by
    simp only [peak, le_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  repeat' first | constructor | linarith

def hinge (z s : ℝ) := max (s - z) 0

theorem peak_formula {L : ℝ} (h : L ≤ 1) (a b p : ℝ) :
    peak L a b p = 1 + p - b -
      (hinge (a + b) (1 + p) + hinge (2 - 2 * L + a + b) (1 + p)) / 2 := by
  unfold peak hinge
  by_cases h₁ : 1 + p ≤ a + b
  · rw [max_eq_right (by linarith : 1 + p - (a + b) ≤ 0),
      max_eq_right (by linarith : 1 + p - (2 - 2 * L + a + b) ≤ 0),
      min_eq_left (by linarith : p + 1 - b ≤ (1 + p + a - b) / 2),
      min_eq_right (by linarith)]
    ring
  rw [max_eq_left (by linarith : 0 ≤ 1 + p - (a + b)),
    min_eq_right (by linarith : (1 + p + a - b) / 2 ≤ p + 1 - b)]
  by_cases h₂ : 1 + p ≤ 2 - 2 * L + a + b
  · rw [max_eq_right (by linarith : 1 + p - (2 - 2 * L + a + b) ≤ 0),
      min_eq_right (by linarith)]
    ring
  rw [max_eq_left (by linarith : 0 ≤ 1 + p - (2 - 2 * L + a + b)),
    min_eq_left (by linarith)]
  ring

variable {I : Type*} [Fintype I] (v : I → ℝ)

def variation : ℝ := (∑ i, |v i|) / 2

def context (y : I → ℝ) := (∑ i, (|y i| + |v i - y i|)) / 2

theorem context_split (y : I → ℝ) : context v y = variation v + over univ v y := by
  unfold context variation over
  simp_rw [split_move, sum_add_distrib, ← mul_sum]
  ring

theorem column_sums (hv : ∑ i, v i = 0) :
    high univ v = variation v ∧ low univ v = -variation v := by
  have h1 : high univ v + low univ v = 0 := by
    unfold high low
    simp_rw [← sum_add_distrib, hi_sum_lo, hv]
  have h2 : high univ v - low univ v = 2 * variation v := by
    unfold high low variation
    simp_rw [← sum_sub_distrib, hi_sub_lo]
    ring
  constructor <;> linarith

theorem mean_le (y : I → ℝ) (hv : ∑ i, v i = 0) (hy : context v y ≤ 1) :
    |∑ i, y i| ≤ 1 := by
  have h1 := group_gap univ v y
  obtain ⟨ha,hb⟩ := column_sums v hv
  rw [ha, hb, gap, max_le_iff, max_le_iff] at h1
  rw [context_split] at hy
  rw [abs_le]
  constructor <;> linarith [h1.2.1, h1.2.2]

variable [DecidableEq I] (S : Finset I)

theorem complement (hv : ∑ i, v i = 0) :
    low Sᶜ v = -low S v - variation v ∧ high Sᶜ v = variation v - high S v := by
  obtain ⟨ha,hb⟩ := column_sums v hv
  have hlo : low S v + low Sᶜ v = low univ v := sum_add_sum_compl _ _
  have hhi : high S v + high Sᶜ v = high univ v := sum_add_sum_compl _ _
  constructor <;> linarith

omit [DecidableEq I] in
theorem bounds (hv : ∑ i, v i = 0) :
    0 ≤ high S v ∧ 0 ≤ -low S v ∧ high S v ≤ variation v ∧ -low S v ≤ variation v := by
  classical
  obtain ⟨hl,hh⟩ := complement v S hv
  have hh' (s : Finset I) : 0 ≤ high s v := sum_nonneg fun _ _ => le_max_right _ _
  have hl' (s : Finset I) : low s v ≤ 0 := sum_nonpos fun _ _ => min_le_right _ _
  exact ⟨hh' S, neg_nonneg.mpr (hl' S), by linarith [hh' Sᶜ], by linarith [hl' Sᶜ]⟩

theorem two_groups {p Y : ℝ} (hS : S.Nonempty) (hN : Sᶜ.Nonempty) :
    (∃ y : I → ℝ, ∑ i, y i = p ∧ ∑ i ∈ S, y i = Y ∧ context v y ≤ 1) ↔
      gap (low S v) (high S v) Y + gap (low Sᶜ v) (high Sᶜ v) (p - Y) ≤ 1 - variation v := by
  have ho (y : I → ℝ) : over S v y + over Sᶜ v y = over univ v y := sum_add_sum_compl _ _
  constructor
  · rintro ⟨y,hp,hY,hy⟩
    have hp' : ∑ i ∈ Sᶜ, y i = p - Y := by linarith [sum_add_sum_compl S y]
    rw [context_split, ← ho y] at hy
    rw [← hp', ← hY]
    exact (add_le_add (group_gap _ _ _) (group_gap _ _ _)).trans (by linarith)
  intro hg
  obtain ⟨u,hu,hgu⟩ := realize_group S v hS Y
  obtain ⟨w,hw,hgw⟩ := realize_group Sᶜ v hN (p - Y)
  let f := fun i => if i ∈ S then u i else w i
  have h1 (i : I) (h : i ∈ S) : f i = u i := ite_eq_left h
  have h2 (i : I) (h : i ∈ Sᶜ) : f i = w i := ite_eq_right (mem_compl.mp h)
  have h3 : ∑ i ∈ S, f i = Y := (sum_congr rfl h1).trans hu
  refine ⟨f, ?_, h3, ?_⟩
  · rw [← sum_add_sum_compl S, h3, sum_congr rfl h2, hw]
    ring
  have h4 : over S v f = over S v u := sum_congr rfl fun i hi => by rw [h1 i hi]
  have h5 : over Sᶜ v f = over Sᶜ v w := sum_congr rfl fun i hi => by rw [h2 i hi]
  rw [context_split, ← ho, h4, h5, hgu, hgw]
  linarith

def amount (S : Finset I) : ℝ := ∑ i ∈ S, |v i|

omit [Fintype I] [DecidableEq I] in
theorem amount_eq : amount v S = high S v - low S v := by
  unfold amount high low
  simp_rw [← sum_sub_distrib, hi_sub_lo]

theorem edge_bounds (h : variation v ≤ 1) :
    0 ≤ amount v S ∧ amount v S ≤ 2 - amount v Sᶜ ∧ 2 - amount v Sᶜ ≤ 2 := by
  have h0 (s : Finset I) : 0 ≤ amount v s := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : amount v S + amount v Sᶜ = 2 * variation v := by
    unfold amount variation
    rw [sum_add_sum_compl]
    ring
  exact ⟨h0 S, by linarith, by linarith [h0 Sᶜ]⟩

def best (S : Finset I) (p : ℝ) := 1 + p + low S v -
    (hinge (amount v S) (1 + p) + hinge (2 - amount v Sᶜ) (1 + p)) / 2

theorem column_best (hS : S.Nonempty) (hN : Sᶜ.Nonempty)
    (hv : ∑ i, v i = 0) (hl : variation v ≤ 1) {p : ℝ} (hp : |p| ≤ 1) :
    IsGreatest {Y | ∃ y : I → ℝ, ∑ i, y i = p ∧ ∑ i ∈ S, y i = Y ∧ context v y ≤ 1}
      (best v S p) := by
  obtain ⟨hl',hh'⟩ := complement v S hv
  obtain ⟨ha,hb,ha',hb'⟩ := bounds v S hv
  have h0 : best v S p = peak (variation v) (high S v) (-low S v) p := by
    rw [peak_formula hl, best, amount_eq, amount_eq, hl', hh']
    ring_nf
  rw [h0]
  constructor
  · rw [Set.mem_ofPred_eq, two_groups v S hS hN, hl', hh']
    simpa only [neg_neg] using peak_ok ha hb ha' hb' hl hp
  intro Y hY
  rw [Set.mem_ofPred_eq, two_groups v S hS hN, hl', hh'] at hY
  apply peak_bound
  simpa only [neg_neg] using hY

omit [DecidableEq I] in
theorem free_column (h : Nonempty I) (hv : ∑ i, v i = 0)
    (hl : variation v ≤ 1) {p : ℝ} (hp : |p| ≤ 1) :
    ∃ y : I → ℝ, ∑ i, y i = p ∧ context v y ≤ 1 := by
  obtain ⟨y,hp',hy⟩ := realize_group univ v univ_nonempty p
  obtain ⟨ha,hb⟩ := column_sums v hv
  refine ⟨y,hp',?_⟩
  rw [context_split, hy, ha, hb]
  obtain ⟨a,b⟩ := abs_le.mp hp
  rw [← le_sub_iff_add_le', gap, max_le_iff, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

end CHSH.Quantum.Shared.BoxPrice
