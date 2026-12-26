module
public import LeanSmallProblems.CHSH.DetectorNoSignal

/-! # From detector tables to independent efficiencies and finite EPR witnesses -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} {X : I → Type*}

def uniform (Y : Type*) [Fintype Y] [Nonempty Y] : Prob Y :=
  Prob.ofWeights (fun _ => 1 / (Fintype.card Y : ℝ)) (by intro; positivity)
    (by simp [Fintype.card_ne_zero])

def fraction {Y : Type*} [Fintype Y] [Nonempty Y] (c : Y → Bool) :=
  (uniform Y).E fun x => if c x then 1 else 0

theorem fraction_bit {Y : Type*} [Fintype Y] [Nonempty Y] (c : Y → Bool) (b : Bool) :
    (uniform Y).E (fun x => if c x = b then 1 else 0) = bit (fraction c) b := by
  cases b
  · have h := (uniform Y).add (fun x => if c x = true then 1 else 0)
      (fun x => if c x = false then 1 else 0)
    have e (x : Y) :
        (if c x = true then (1 : ℝ) else 0) + (if c x = false then 1 else 0) = 1 := by
      cases c x <;> simp
    simp_rw [e, Prob.const] at h
    simp only [bit, Bool.false_eq_true, ↓reduceIte, fraction]
    linarith
  · rfl

theorem fraction_bounds {Y : Type*} [Fintype Y] [Nonempty Y] (c : Y → Bool) :
    0 ≤ fraction c ∧ fraction c ≤ 1 :=
  ⟨Prob.pos _ _ (by intro; split <;> norm_num),
    ((uniform Y).mono (g := fun _ => 1) (by intro; split <;> norm_num)).trans_eq
      ((uniform Y).const _)⟩

theorem Single.fraction_le {Y : Type*} [Fintype Y] [Nonempty Y] {c : Y → Bool}
    (h : Single c) : fraction c ≤ 1 / (Fintype.card Y : ℝ) := by
  by_cases ha : ∃ y, c y = true
  · obtain ⟨y, hy⟩ := ha
    change (∑ x, (1 / (Fintype.card Y : ℝ)) * (if c x then 1 else 0)) ≤ _
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp [hy]
    · intro z _ hzy
      have hn : ¬c z = true := fun hz => hzy (h _ _ hz hy)
      simp [hn]
  · push Not at ha
    unfold fraction
    simp [ha, Prob.const]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

def rate (C : Marks X) := fun i => fraction (C i)

omit [DecidableEq I] in
theorem Allowed.simple {C : Marks X} (h : Allowed C) :
    Simple (cutoff X) univ (rate C) := by
  refine ⟨fun i _ => fraction_bounds _, fun i _ j _ hi hj => ?_⟩
  by_contra e
  rcases h i j e with a|a
  · exact (not_lt_of_ge a.fraction_le) hi
  · exact (not_lt_of_ge a.fraction_le) hj

theorem Hull.to_mix {T : (I → Bool) → ℝ} (h : Hull (X := X) (fun _ => T)) :
    Mix (cutoff X) univ T := by
  classical
  obtain ⟨μ, hμ⟩ := h
  let U := Prob.product (fun i => uniform (X i))
  have mass (w : I → Bool) (C : Legal X) :
      U.E (fun x => if flags C.val x = w then 1 else 0) = law univ (rate C.val) w := by
    have e := product_flags (fun i => uniform (X i)) C.val (rate C.val)
      (fun i => fraction_bit (C.val i)) (fun z => if z = w then 1 else 0)
    simp only [mul_ite, mul_zero, mul_one, Fintype.sum_ite_eq'] at e
    simpa [U, flags, funext_iff] using e
  have e : T = ∑ C : Legal X, μ.mass C • law univ (rate C.val) := by
    ext w
    have ht (x : ∀ i, X i) :
        μ.E (fun C => if flags C.val x = w then 1 else 0) = T w := by
      simpa using hμ x (fun z => if z = w then 1 else 0)
    have hc := U.commute μ (fun x C => if flags C.val x = w then 1 else 0)
    simp_rw [ht, U.const, mass w] at hc
    rw [μ.via_mass] at hc
    simpa [sum_apply] using hc
  rw [e]
  exact .sum _ _ fun C _ => .scale _ (μ.mass_nonneg C) (.atom _ C.property.simple)

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem independent_stochastic {r : I → ℝ} (h : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    Stochastic (X := X) (fun _ => law univ r) := by
  refine ⟨fun _ w => ?_, fun _ => law_mass r⟩
  change 0 ≤ law univ r w
  rw [law_apply]
  refine prod_nonneg fun i _ => ?_
  unfold bit
  split
  · exact (h i).1
  · exact sub_nonneg.mpr (h i).2

variable [Nonempty I] [∀ i, DecidableEq (X i)]

/-- Equalities at every mask and every input, versus the explicit Bell-pair probes. -/
theorem probes_iff_mix {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    (∀ t, Local (probe X t) (fun _ => law univ r)) ↔ Mix (cutoff X) univ (law univ r) :=
  ⟨fun h => (hull_of_probes (X := X) (independent_stochastic hr) h).to_mix,
   fun h t => (probe_ns X t).local_of_mix h⟩

theorem probes_iff_cost {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hm : ∀ i, 1 < Fintype.card (X i)) :
    (∀ t, Local (probe X t) (fun _ => law univ r)) ↔
       ∑ i, need (cutoff X i) (r i) ≤ 1 := by
  rw [probes_iff_mix hr]
  refine independent_iff ?_ (fun i _ => hr i)
  intro i _
  have hn : 1 < (Fintype.card (X i) : ℝ) := by exact_mod_cast hm i
  have hp : 0 < (Fintype.card (X i) : ℝ) := by linarith
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

/-- Strictly beyond the budget there is a finite length, even for heterogeneous rates. -/
theorem above_budget {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hm : ∀ i, 1 < Fintype.card (X i)) :
    (∃ t, ¬Local (probe X t) (fun _ => law univ r)) ↔
      1 < ∑ i, need (cutoff X i) (r i) := by
  rw [← not_forall, probes_iff_cost hr hm, not_le]

/-- Sharp common threshold. The left side asks for a violation by a concrete
finite tensor product of independent CHSH probes with the original settings. -/
theorem common_threshold {M : ℕ} (hM : 1 < M) (hs : ∀ i, Fintype.card (X i) = M)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∃ t, ¬Local (probe X t) (fun _ => law univ (fun _ => η))) ↔
      (Fintype.card I : ℝ) / (((Fintype.card I : ℝ) - 1) * M + 1) < η := by
  have e : cutoff X = fun _ => 1 / (M : ℝ) := by ext i; simp [cutoff, hs]
  rw [← not_forall, probes_iff_mix (fun _ => ⟨h0, h1⟩), e,
    symmetric_iff _ univ_nonempty (by exact_mod_cast hM) h0 h1, card_univ, not_le]

end CHSH.Detector
