module
public import LeanSmallProblems.CHSH.DetectorParallel

/-! # One Bell pair embedded in a finite multipartite Hilbert space -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

open Matrix

variable {I : Type*} {X : I → Type*} [DecidableEq I]

def place {D : Type*} (k : Link X) (z : D) (a : D × D) (i : I) : D :=
  if i = src k then a.1 else if i = dst k then a.2 else z

theorem place_src {D : Type*} (k : Link X) (z : D) (a : D × D) :
    place k z a (src k) = a.1 := by simp [place]

theorem place_dst {D : Type*} (k : Link X) (z : D) (a : D × D) :
    place k z a (dst k) = a.2 := by simp [place, (apart k).symm]

theorem place_inj {D : Type*} (k : Link X) (z : D) : Function.Injective (place k z) := by
  intro a b h
  exact Prod.ext (by simpa [place_src] using congrFun h (src k))
    (by simpa [place_dst] using congrFun h (dst k))

variable [Fintype I]

/-- The two active qubit systems share the Bell state. Every other tensor factor
is the same fixed unit vector. -/
def wireState (k : Link X) (u : I → Fin 2) : ℝ :=
  ∑ a, if u = place k 0 a then epr a else 0

theorem wireState_sum (k : Link X) (f : (I → Fin 2) → ℝ) :
    ∑ u, wireState k u * f u = ∑ a, epr a * f (place k 0 a) := by
  simp only [wireState, sum_mul]
  rw [sum_comm]
  simp

theorem wireState_unit (k : Link X) : ∑ u, wireState k u * wireState k u = 1 := by
  rw [wireState_sum]
  simp only [wireState, (place_inj k (0 : Fin 2)).eq_iff]
  simpa [dotProduct] using epr_unit

def idle (a : Bool) : Qubit := if a then 0 else 1

theorem idle_pvm : BinaryPVM idle := by
  constructor
  · intro a
    unfold idle
    split <;> simp
  · simp [idle]

variable [∀ i, DecidableEq (X i)]

def portBit (k : Port X) (i : I) (x : X i) := decide ((⟨i, x⟩ : Port X) = k)

omit [Fintype I] in
theorem portBit_eq (x : ∀ i, X i) (k : Port X) :
    portBit k k.1 (x k.1) = selectBit x k := by
  rcases k with ⟨j, y⟩
  simp [portBit, selectBit]

def wireObs (k : Link X) (i : I) (x : X i) :=
  if i = src k then alicePVM (portBit k.val.1 i x)
  else if i = dst k then bobPVM (portBit k.val.2 i x) else idle

omit [Fintype I] in
theorem wireObs_pvm (k : Link X) (i : I) (x : X i) : BinaryPVM (wireObs k i x) := by
  unfold wireObs
  split
  · exact alice_pvm _
  · split
    · exact bob_pvm _
    · exact idle_pvm

def wire (k : Link X) : Experiment X Bool (Fin 2) where
  state := wireState k
  unit := wireState_unit k
  obs := wireObs k
  herm i x a := ((wireObs_pvm k i x).1 a).1
  idem i x a := ((wireObs_pvm k i x).1 a).2
  complete i x := (wireObs_pvm k i x).2

omit [DecidableEq I] in
theorem two_entries {i j : I} (e : i ≠ j) (f : I → ℝ)
    (h : ∀ l, l ≠ i → l ≠ j → f l = 1) :
    ∏ l, f l = f i * f j := by
  classical
  rw [← mul_prod_erase _ f (mem_univ i)]
  congr 1
  rw [prod_eq_single_of_mem j (mem_erase.mpr ⟨e.symm, mem_univ _⟩)]
  exact fun l hl hj => h l (mem_erase.mp hl).1 hj

theorem wire_product (k : Link X) (x : ∀ i, X i) (a : Bool × Bool)
    (u v : Fin 2 × Fin 2) :
    ∏ i, wireObs k i (x i) (place k false a i) (place k 0 u i) (place k 0 v i) =
      ((alicePVM (firstBit x k) a.1).kronecker (bobPVM (secondBit x k) a.2)) u v := by
  rw [two_entries (apart k)]
  · simp only [wireObs, place_src, place_dst, (apart k).symm, ↓reduceIte]
    rw [show portBit k.val.1 (src k) (x (src k)) = firstBit x k from portBit_eq x _,
      show portBit k.val.2 (dst k) (x (dst k)) = secondBit x k from portBit_eq x _]
    rfl
  · intro l hl hj
    have hz : place k false a l = false := by simp [place, hl, hj]
    simp only [wireObs, hl, hj, idle, hz, Bool.false_eq_true, ↓reduceIte]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) (place k 0 u l) (place k 0 v l) = 1
    rw [Matrix.one_apply]
    simp [place, hl, hj]

theorem wire_born_on (k : Link X) (x : ∀ i, X i) (a : Bool × Bool) :
    (wire k).born x (place k false a) = pairMass (firstBit x k) (secondBit x k) a := by
  unfold Experiment.born
  simp only [wire, wireState_sum, wire_product]
  rw [pairMass_eq_born _ _ a.1 a.2]
  simp only [Matrix.mulVec, dotProduct, mul_comm]

theorem wire_born_off (k : Link X) (x : ∀ i, X i) (a : I → Bool)
    (h : ¬∃ y, place k false y = a) : (wire k).born x a = 0 := by
  have hb : ∃ i, i ≠ src k ∧ i ≠ dst k ∧ a i = true := by
    by_contra! hf
    refine h ⟨(a (src k), a (dst k)), ?_⟩
    ext i
    unfold place
    split
    · rename_i e; rw [e]
    · split
      · rename_i e; rw [e]
      · exact (Bool.eq_false_iff.mpr (hf i (by assumption) (by assumption))).symm
  obtain ⟨i, hi, hj, ha⟩ := hb
  apply sum_eq_zero
  intro u _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro v _
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ i) (by simp [wire, wireObs, hi, hj, ha, idle])

/-- Equality on arbitrary joint answer assignments, including the zero entries. -/
theorem wire_born (k : Link X) (x : ∀ i, X i) (a : I → Bool) :
    (wire k).born x a = (pair (firstBit x k) (secondBit x k)).E
      (fun o => if place k false o = a then 1 else 0) := by
  by_cases h : ∃ y, place k false y = a
  · obtain ⟨y, rfl⟩ := h
    rw [wire_born_on]
    simp [pair, Prob.ofWeights, (place_inj k false).eq_iff]
  · rw [wire_born_off k x a h]
    push Not at h
    simp [h, Prob.const]

end CHSH.Detector
