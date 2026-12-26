module
public import LeanSmallProblems.CHSH.DetectorSeparation

/-! # Nonsignalling and exact mask classification for the explicit probe family -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*}

theorem Prob.product_redact [Fintype I] [DecidableEq I] {Y : I → Type*}
    [∀ i, Fintype (Y i)] (μ ν : ∀ i, Prob (Y i)) (r : ∀ i, Y i → Y i)
    (h : ∀ i (f : Y i → ℝ), (μ i).E (fun z => f (r i z)) = (ν i).E (fun z => f (r i z)))
    (g : (∀ i, Y i) → ℝ) :
    (product μ).E (fun v => g fun i => r i (v i)) =
    (product ν).E (fun v => g fun i => r i (v i)) := by
  classical
  let R (v : ∀ i, Y i) := fun i => r i (v i)
  have meas (η : ∀ i, Prob (Y i)) (z : ∀ i, Y i) :
      ((product η).map R).mass z =
      ∏ i, (η i).E (fun a => if r i a = z i then 1 else 0) := by
    rw [← product_test η (fun i a => if r i a = z i then 1 else 0)]
    apply (product η).congr
    intro v
    simp [R, prod_boole, funext_iff]
  change ((product μ).map R).E g = ((product ν).map R).E g
  rw [via_mass, ((product ν).map R).via_mass]
  refine sum_congr rfl fun z _ => ?_
  rw [meas, meas]
  congr 1
  exact prod_congr rfl fun i _ => h i (fun a => if a = z i then 1 else 0)

theorem pair_first (x y : Bool) (f : Bool → ℝ) :
    (pair x y).E (fun z => f z.1) = ∑ a, 1 / 2 * f a := by
  change ∑ o, pairMass x y o * f o.1 = _
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul, pairMass_left]

theorem pair_second (x y : Bool) (f : Bool → ℝ) :
    (pair x y).E (fun z => f z.2) = ∑ a, 1 / 2 * f a := by
  change ∑ o, pairMass x y o * f o.2 = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [← sum_mul, pairMass_right]

def redact (x y x' y' : Bool) (o : Bool × Bool) : Bool × Bool :=
  (if x = x' then o.1 else false, if y = y' then o.2 else false)

theorem pair_redact (x y x' y' : Bool) (f : Bool × Bool → ℝ) :
    (pair x y).E (fun u => f (redact x y x' y' u)) =
      (pair x' y').E (fun u => f (redact x y x' y' u)) := by
  by_cases e : x = x'
  · subst x'
    by_cases d : y = y'
    · subst y'; rfl
    simp only [redact, d, ↓reduceIte]
    rw [pair_first x y (fun a => f (a, false)), pair_first x y' (fun a => f (a, false))]
  · by_cases d : y = y'
    · subst y'
      simp only [redact, e, ↓reduceIte]
      rw [pair_second x y (fun b => f (false, b)), pair_second x' y (fun b => f (false, b))]
    · simp [redact, e, d, Prob.const]

variable [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem probe_ns (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (t : ℕ) :
    NS (probe X t) := by
  intro x y f hf
  let r (k : Link X) := redact (firstBit x k) (secondBit x k) (firstBit y k) (secondBit y k)
  let R (k : Link X) (v : PairRun t) := fun i => r k (v i)
  have hR (k : Link X) (g : PairRun t → ℝ) :
      (play t x k).E (fun v => g (R k v)) = (play t y k).E (fun v => g (R k v)) :=
    Prob.product_redact (fun _ => pair (firstBit x k) (secondBit x k))
      (fun _ => pair (firstBit y k) (secondBit y k)) (fun _ => r k)
      (fun _ => pair_redact _ _ _ _) g
  let g (v : Link X → PairRun t) := f (showBits v)
  have eg (v : Link X → PairRun t) : g v = g (fun k => R k (v k)) := by
    apply hf
    intro i hi
    ext k l
    by_cases e : i = src k
    · subst i
      have h : firstBit x k = firstBit y k := by
        unfold firstBit selectBit
        unfold src at hi
        rw [hi]
      simp [showBits, R, r, redact, h]
    · by_cases d : i = dst k
      · subst i
        have h : secondBit x k = secondBit y k := by
          unfold secondBit selectBit
          unfold dst at hi
          rw [hi]
        simp [showBits, e, R, r, redact, h]
      · simp [showBits, e, d]
  change (Prob.product (play t x)).E g = (Prob.product (play t y)).E g
  exact ((Prob.product (play t x)).congr eg).trans
    ((Prob.product_redact (play t x) (play t y) R hR g).trans
    ((Prob.product (play t y)).congr eg).symm)

variable [Nonempty I] [∀ i, Nonempty (X i)]

/-- A single explicit family of finite, nonsignalling EPR probes suffices for
the same universal detection criterion as the entire nonsignalling class. -/
theorem hull_iff_probes {T : Mask X} (ht : Stochastic T) :
    Hull T ↔ ∀ t, Local (probe X t) T :=
  ⟨fun h t => (probe_ns X t).local_of_hull h, hull_of_probes ht⟩

theorem probes_complete {T : Mask X} (ht : Stochastic T)
    (hall : ∀ t, Local (probe X t) T) {A : I → Type*} [∀ i, Finite (A i)]
    {P : Source X A} (h : NS P) : Local P T :=
  h.local_of_hull (hull_of_probes ht hall)

end CHSH.Detector
