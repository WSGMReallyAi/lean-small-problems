module
public import LeanSmallProblems.CHSH.SharedElimination
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # The cone of click patterns with at most one unrestricted detector -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*}

/-- A detector responds with rate x. The Boolean value records the entire click flag. -/
def bit (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

def gate (i : I) (x : ℝ) : (I → Bool) → ℝ := fun w => bit x (w i)

/-- Unused coordinates are absent factors. -/
def law (s : Finset I) (r : I → ℝ) : (I → Bool) → ℝ := ∏ i ∈ s, gate i (r i)

/-- At all but possibly one site, one randomized setting suffices.
For m settings the cutoff p is 1/m. -/
def Simple (p : I → ℝ) (s : Finset I) (r : I → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) ∧
  (∀ i ∈ s, ∀ j ∈ s, p i < r i → p j < r j → i = j)

/-- A finite nonnegative combination, with a shared choice for all flags. -/
inductive Mix (p : I → ℝ) (s : Finset I) : ((I → Bool) → ℝ) → Prop
  | zero : Mix p s 0
  | atom (r : I → ℝ) (ok : Simple p s r) : Mix p s (law s r)
  | add {x y} : Mix p s x → Mix p s y → Mix p s (x + y)
  | scale {x} (c : ℝ) : 0 ≤ c → Mix p s x → Mix p s (c • x)

variable {p r : I → ℝ} {s t : Finset I} {i : I} {a : ℝ} {x : (I → Bool) → ℝ}

theorem law_apply (s : Finset I) (r : I → ℝ) (w : I → Bool) :
    law s r w = ∏ j ∈ s, bit (r j) (w j) := by
  simp [law, gate]

theorem law_mass [Fintype I] [DecidableEq I] (r : I → ℝ) :
    ∑ w, law univ r w = 1 := by
  simp only [law_apply]
  rw [← Fintype.prod_sum (fun i b => bit (r i) b)]
  simp [bit]

theorem Simple.mono (h : Simple p s r) (ht : t ⊆ s) : Simple p t r :=
  ⟨fun j hj => h.1 j (ht hj), fun j hj k hk => h.2 j (ht hj) k (ht hk)⟩

theorem Mix.sum {J : Type*} (t : Finset J) (f : J → (I → Bool) → ℝ)
    (h : ∀ j ∈ t, Mix p s (f j)) : Mix p s (∑ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert j u hj ih =>
    rw [sum_insert hj]
    exact .add (h j (mem_insert_self ..)) (ih fun k hk => h k (mem_insert_of_mem hk))

section
variable [DecidableEq I]

theorem law_insert (hi : i ∉ s) (r : I → ℝ) :
    law (insert i s) r = gate i (r i) * law s r := prod_insert hi

theorem law_update (hi : i ∉ s) (r : I → ℝ) (a : ℝ) :
    law (insert i s) (Function.update r i a) = gate i a * law s r := by
  rw [law_insert hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem Mix.extend (h : Mix p s x) (hi : i ∉ s)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hap : a ≤ p i) :
    Mix p (insert i s) (gate i a * x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | atom r hr =>
    rw [← law_update hi]
    refine .atom _ ⟨?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using And.intro ha ha'
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hr.1 j hj
    · intro j hj k hk hj' hk'
      have help (l : I) (hl : l ∈ insert i s) (hl' : p l < Function.update r i a l) :
          l ∈ s ∧ p l < r l := by
        rcases mem_insert.mp hl with rfl | hl
        · rw [Function.update_self] at hl'
          exact (not_lt_of_ge hap hl').elim
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)] at hl'
          exact ⟨hl, hl'⟩
      obtain ⟨j1, j2⟩ := help j hj hj'
      obtain ⟨k1, k2⟩ := help k hk hk'
      exact hr.2 j j1 k k1 j2 k2
  | add _ _ h1 h2 => rw [mul_add]; exact .add h1 h2
  | scale c hc _ ih => rw [mul_smul_comm]; exact .scale _ hc ih

/-- Summing one hidden coordinate preserves a common mixture. -/
def forget (i : I) (f : (I → Bool) → ℝ) : (I → Bool) → ℝ :=
  fun w => f (Function.update w i false) + f (Function.update w i true)

theorem forget_law (hi : i ∈ s) (r : I → ℝ) :
    forget i (law s r) = law (s.erase i) r := by
  ext w
  have aux (b : Bool) : law s r (Function.update w i b) = bit (r i) b * law (s.erase i) r w := by
    rw [law_apply, law_apply, ← mul_prod_erase _ _ hi, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [forget, aux, bit, Bool.false_eq_true, ↓reduceIte]
  ring

theorem Mix.forget_one (h : Mix p s x) (hi : i ∈ s) :
    Mix p (s.erase i) (forget i x) := by
  induction h with
  | zero =>
    have hh : forget i 0 = 0 := by ext; simp [forget]
    rw [hh]; exact .zero
  | atom r hr =>
    rw [forget_law hi]
    exact .atom _ (hr.mono (erase_subset i s))
  | @add y z _ _ ih jh =>
    have hh : forget i (y+z) = forget i y + forget i z := by
      ext; simp [forget]; ring
    rw [hh]; exact .add ih jh
  | @scale y c hc _ ih =>
    have hh : forget i (c • y) = c • forget i y := by
      ext; simp [forget, mul_add]
    rw [hh]; exact .scale _ hc ih

end

theorem restrict_law {s : Finset I} (ht : t ⊆ s) (h : Mix p s (law s r)) : Mix p t (law t r) := by
  classical
  by_cases hs : s ⊆ t
  · rwa [Subset.antisymm ht hs]
  obtain ⟨j, hj, hj'⟩ := not_subset.mp hs
  have hsm := h.forget_one hj
  rw [forget_law hj] at hsm
  exact restrict_law (s := s.erase j) (subset_erase.mpr ⟨ht, hj'⟩) hsm
termination_by s.card
decreasing_by
  classical
  exact card_erase_lt_of_mem hj

theorem Mix.finite (h : Mix p s x) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (b : J → I → ℝ),
      (∀ j, 0 ≤ c j) ∧ (∀ j, Simple p s (b j)) ∧ x = ∑ j, c j • law s (b j) := by
  induction h with
  | zero =>
    exact ⟨Empty, inferInstance, 0, 0, fun j => j.elim, fun j => j.elim, by simp⟩
  | atom r hr =>
    exact ⟨Unit, inferInstance, 1, fun _ => r, by simp, fun _ => hr, by simp⟩
  | add _ _ ih jh =>
    obtain ⟨J, hJ, c, b, hc, hb, e⟩ := ih
    obtain ⟨K, hK, d, a, hd, ha, f⟩ := jh
    refine ⟨J ⊕ K, inferInstance, Sum.elim c d, Sum.elim b a, ?_, ?_, ?_⟩
    · rintro (j|k)
      · exact hc j
      · exact hd k
    · rintro (j|k)
      · exact hb j
      · exact ha k
    · simp [Fintype.sum_sum_type, e, f]
  | scale t ht _ ih =>
    obtain ⟨J, hJ, c, b, hc, hb, e⟩ := ih
    refine ⟨J, hJ, fun j => t * c j, b, fun j => mul_nonneg ht (hc j), hb, ?_⟩
    simp only [e, Finset.smul_sum, mul_smul]

/-- Explicitly normalized weights. One finite mixture realizes all click patterns. -/
theorem normalized_iff [Fintype I] (p r : I → ℝ) :
    Mix p univ (law univ r) ↔
      ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (b : J → I → ℝ),
        (∀ j, 0 ≤ c j) ∧ (∑ j, c j) = 1 ∧ (∀ j, Simple p univ (b j)) ∧
        ∀ w, law univ r w = ∑ j, c j * law univ (b j) w := by
  classical
  constructor
  · intro h
    obtain ⟨J, hJ, c, b, hc, hb, e⟩ := h.finite
    have h' (w) : law univ r w = ∑ j, c j * law univ (b j) w := by
      simpa [sum_apply] using congrFun e w
    refine ⟨J, hJ, c, b, hc, ?_, hb, h'⟩
    have eh := law_mass r
    simp_rw [h'] at eh
    rw [sum_comm] at eh
    simpa [← Finset.mul_sum, law_mass] using eh
  · rintro ⟨J, hJ, c, b, hc, _, hb, e⟩
    have eq : law univ r = ∑ j, c j • law univ (b j) := by
      ext w
      simpa [sum_apply] using e w
    rw [eq]
    exact .sum _ _ fun j _ => .scale _ (hc j) (.atom _ (hb j))

end CHSH.Detector
