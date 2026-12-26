module
public import LeanSmallProblems.CHSH.DetectorWire

/-! # A common finite tensor-product realization of the separating probes -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev Register (X : I → Type*) (t : ℕ) := Link X → Fin t → Fin 2

/-- Group every wire and every repetition by party, without changing the input set. -/
def apparatus (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (t : ℕ) :
    Experiment X (Link X → Fin t → Bool) (Register X t) :=
  parallel fun k => parallel fun _ => wire k

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem showBits_eq_iff {t : ℕ} (v : Link X → PairRun t) (a : I → Link X → Fin t → Bool) :
    showBits v = a ↔ ∀ k l, place k false (v k l) = fun i => a i k l := by
  constructor
  · rintro rfl k l
    rfl
  · intro h
    exact funext fun i => funext fun k => funext fun l => congrFun (h k l) i

theorem apparatus_realizes (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (t : ℕ) : Realizes (apparatus X t) (probe X t) := by
  intro x a
  let f (k : Link X) (l : Fin t) (o : Bool × Bool) : ℝ :=
    if place k false o = (fun i => a i k l) then 1 else 0
  have readout (v : Link X → PairRun t) :
      (if showBits v = a then (1 : ℝ) else 0) = ∏ k, ∏ l, f k l (v k l) := by
    simp [f, prod_boole, showBits_eq_iff]
  have p (k : Link X) :
      (play t x k).E (fun w => ∏ l, f k l (w l)) =
        ∏ l, (wire k).born x (fun i => a i k l) := by
    unfold play
    rw [Prob.product_test _ (f k)]
    exact prod_congr rfl fun l _ => (wire_born k x _).symm
  have q : (probe X t x).mass a =
      (Prob.product (play t x)).E (fun w => ∏ k, ∏ l, f k l (w k l)) := by
    apply (Prob.product (play t x)).congr
    intro v
    rw [← readout v]
    by_cases he : showBits v = a <;> simp [he]
  rw [q, Prob.product_test (play t x) (fun k w => ∏ l, f k l (w l))]
  simp only [apparatus, parallel_born, p]

variable [Nonempty I] [∀ i, Nonempty (X i)]

omit [Nonempty I] in
/-- Any forbidden flag law has a finite-dimensional projective witness, with
a unit state and local measurement matrices on the displayed finite registers. -/
theorem finite_projective_witness {T : Mask X} (ht : Stochastic T) (h : ¬Hull T) :
    ∃ t : ℕ, Realizes (apparatus X t) (probe X t) ∧
      NS (probe X t) ∧ ¬ Local (probe X t) T := by
  obtain ⟨t, e⟩ := finite_witness ht h
  exact ⟨t, apparatus_realizes X t, probe_ns X t, e⟩

theorem sharp_independent {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hm : ∀ i, 1 < Fintype.card (X i)) :
    (∃ t : ℕ, Realizes (apparatus X t) (probe X t) ∧
      NS (probe X t) ∧ ¬Local (probe X t) (fun _ => law univ r)) ↔
      1 < ∑ i, need (cutoff X i) (r i) := by
  simp only [apparatus_realizes, probe_ns, true_and]
  exact above_budget hr hm

theorem sharp_symmetric {M : ℕ} (hM : 1 < M) (hs : ∀ i, Fintype.card (X i) = M)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∃ t : ℕ, Realizes (apparatus X t) (probe X t) ∧
      NS (probe X t) ∧ ¬Local (probe X t) (fun _ => law univ (fun _ => η))) ↔
      (Fintype.card I : ℝ) / (((Fintype.card I : ℝ) - 1) * M + 1) < η := by
  simp only [apparatus_realizes, probe_ns, true_and]
  exact common_threshold hM hs h0 h1

end CHSH.Detector
