module
public import LeanSmallProblems.HomPolynomials.HashCount

/-! # Repeated names and signed queries on whole classes
See notes/hom-names.md. The cost of testing a name with target multiplicity t
is t. The averaging step below uses the sum of squared multiplicities. -/
@[expose] public section
namespace HomClasses
open Finset
variable {I E J D K : Type*} [Fintype I]

def deficit (t h : I → ℕ) := ∑ i, (t i - h i)

theorem mass (t h : I → ℕ) (size : ∑ i, h i ≤ ∑ i, t i) (a : Finset I) :
    ∑ i ∈ a, h i ≤ (∑ i ∈ a, t i) + deficit t h := by
  classical
  have bound : deficit h t ≤ deficit t h := by
    have eq : ∑ i, (h i + (t i - h i)) = ∑ i, (t i + (h i - t i)) :=
      sum_congr rfl (fun i _ => by omega)
    rw [sum_add_distrib,sum_add_distrib] at eq
    unfold deficit
    omega
  calc
    _ ≤ ∑ i ∈ a, (t i + (h i - t i)) := sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left
        (le_trans (sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)) bound) _

/-- One step of weighted sampling. A name costing t i discards a
fraction strictly larger than r * t i / sum(t²) of the remaining bad records. -/
theorem hit (t : I → ℕ) (h : E → I → ℕ) (s : Finset E) (r : ℕ)
    (hs : s.Nonempty) (bad : ∀ e ∈ s, r < deficit t (h e)) :
    ∃ i, r * t i * s.card < (∑ j, t j * t j) * (s.filter fun e => h e i < t i).card := by
  classical
  let Z := ∑ i, t i * t i
  let n := fun i => (s.filter fun e => h e i < t i).card
  have aux : r * s.card < ∑ i, t i * n i := by
    calc
      _ = ∑ _e ∈ s, r := by simp [Nat.mul_comm]
      _ < ∑ e ∈ s, deficit t (h e) := sum_lt_sum_of_nonempty hs bad
      _ ≤ _ := by
        unfold deficit
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        calc
          _ ≤ ∑ e ∈ s, if h e i < t i then t i else 0 :=
            sum_le_sum fun e _ => by split <;> omega
          _ = _ := by rw [← sum_filter]; simp [n,Nat.mul_comm]
  have pos : 0 < Z := by
    by_contra! hz
    have zero (i : I) : t i = 0 := by
      have w := le_trans (single_le_sum (f := fun j => t j * t j)
        (fun j _ => Nat.zero_le _) (mem_univ i)) hz
      simpa using w
    simp [zero] at aux
  by_contra! no
  have imp : Z * (∑ i, t i * n i) ≤ Z * (r * s.card) := by
    rw [mul_sum]
    conv => rhs; unfold Z; rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    calc
      _ = t i * (Z * n i) := by ac_rfl
      _ ≤ t i * (r * t i * s.card) := Nat.mul_le_mul_left _ (no i)
      _ = _ := by ac_rfl
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left aux pos)) imp

/-- Apply a lower-set interpolation basis on the survivors. If the
evaluation of an exponent is independent of the strictly smaller exponents
(here supplied by a nonzero falling-factorial witness), its degree is bounded. -/
theorem degree (t h v : I → ℕ) (a : Finset I) (r : ℕ)
    (size : ∑ i, h i ≤ ∑ i, t i) (ok : deficit t h ≤ r)
    (witness : ∀ i, v i ≤ h i) (supp : ∀ i, i ∉ a → v i = 0) :
    ∑ i, v i ≤ (∑ i ∈ a, t i) + r := by
  have eq : ∑ i ∈ a, v i = ∑ i, v i :=
    sum_subset (subset_univ _) fun i _ hi => supp i hi
  rw [← eq]
  exact (sum_le_sum fun i _ => witness i).trans
    ((mass t h size a).trans (Nat.add_le_add_left ok _))

/-- No consistency assumption on other words is needed. A single word
with nonzero total weight suffices even when some entire fibres cancel. -/
theorem signed [Field K] [DecidableEq (J → D)] [DecidableEq D]
    (s : Finset E) (f : E → J → D) (c : E → K) (u : J → D)
    (nz : ∑ e ∈ s.filter (fun e => f e = u), c e ≠ 0) :
    ∃ (v : J → D) (a : Finset J), 2 ^ a.card ≤ s.card ∧
      ∑ e ∈ s, c e * ∏ i ∈ a, (if f e i = v i then (1 : K) else 0) ≠ 0 := by
  classical
  let g := fun w => ∑ e ∈ s.filter (fun e => f e = w), c e
  let good := (s.image f).filter fun w => g w ≠ 0
  have hu : u ∈ s.image f := by
    by_contra h
    have emp : s.filter (fun e => f e = u) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact h (mem_image.mpr ⟨e,mem_filter.mp he⟩)
    simp [emp] at nz
  obtain ⟨v,hv,a,ha,sep⟩ := HomWords.isolate good ⟨u,mem_filter.mpr ⟨hu,nz⟩⟩
  refine ⟨v,a,ha.trans ((card_filter_le ..).trans card_image_le),?_⟩
  let test := fun w : J → D => ∏ i ∈ a, (if w i = v i then (1 : K) else 0)
  change ∑ e ∈ s, c e * test (f e) ≠ 0
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun e he => mem_image_of_mem f he)]
  have eval (w : J → D) :
      ∑ e ∈ s.filter (fun e => f e = w), c e * test (f e) = g w * test w := by
    unfold g
    rw [sum_mul]
    exact sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2])
  simp_rw [eval]
  rw [sum_eq_single_of_mem v (mem_filter.mp hv).1]
  · simpa [test] using (mem_filter.mp hv).2
  · intro w hw ne
    by_cases z : g w = 0
    · rw [z,zero_mul]
    have dis : ¬∀ i ∈ a, w i = v i := fun h => ne (sep w (mem_filter.mpr ⟨hw,z⟩) h)
    push Not at dis
    obtain ⟨i,hi,fail⟩ := dis
    have zero : test w = 0 := prod_eq_zero hi (ite_eq_right fail)
    rw [zero,mul_zero]
end HomClasses
