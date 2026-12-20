module
public import LeanSmallProblems.CHSH.SharedSpectral

/-! # Moving demands towards the perfect corner and transferring a loss

The perfectly predictable source can be mixed in before applying any simulator.
The box lemma uses the relative topology of the cube, including perfect entries.
-/
@[expose] public section
noncomputable section
open Finset Set
namespace CHSH.Quantum.Shared.Transfer

variable {I : Type*}

def boost (p x : ℝ) := (1-p)*x + p

theorem price [Fintype I] (p : ℝ) (w b : I → ℝ) :
    ∑ i, w i * boost p (b i) =
      (1-p) * (∑ i, w i * b i) + p * ∑ i, w i := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold boost; ring

theorem threshold {h m y p : ℝ} (hh : h < m) :
    y ≤ (1-p)*h + p*m ↔ (y-h)/(m-h) ≤ p := by
  rw [div_le_iff₀ (sub_pos.mpr hh)]
  constructor <;> intro <;> linarith

theorem penalty_cap {value trivial obj L η : ℝ} (he : 0 < η)
    (range : trivial - value ≤ 1) (bound : obj ≤ trivial - η * L)
    (useful : value ≤ obj) : L ≤ 1 / η := by
  rw [le_div_iff₀ he]
  linarith

abbrev Cube (I : Type*) := I → Set.Icc (0 : ℝ) 1

def box (p : ℝ) (b : Cube I) : Set (Cube I) :=
  {x | ∀ i, (b i : ℝ) = 1 ∨ (x i : ℝ) < boost p (b i)}

theorem box_open [Finite I] (p : ℝ) (b : Cube I) : IsOpen (box p b) := by
  unfold box
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  by_cases h : (b i : ℝ) = 1
  · simp [h]
  · simp only [h, false_or]
    exact isOpen_lt (continuous_subtypeVal.comp (continuous_apply i)) continuous_const

theorem covered {p : ℝ} (hp : 0 < p) (b : Cube I) : b ∈ box p b := by
  intro i
  rcases (b i).property.2.eq_or_lt with h|h
  · exact .inl h
  · right
    unfold boost
    nlinarith

theorem dominates {p : ℝ} {b x : Cube I} (h : x ∈ box p b) (i : I) :
    (x i : ℝ) ≤ boost p (b i) := by
  rcases h i with he|he
  · rw [he, boost, mul_one, sub_add_cancel]
    exact (x i).property.2
  · exact he.le

theorem finite_menu [Finite I] {S : Set (Cube I)} (hc : IsCompact S) {p : ℝ} (hp : 0 < p) :
    ∃ T : Finset (Cube I), (T : Set (Cube I)) ⊆ S ∧
      ∀ x ∈ S, ∃ b ∈ T, ∀ i, (x i : ℝ) ≤ boost p (b i) := by
  classical
  obtain ⟨T, sub⟩ := hc.elim_finite_subcover
    (fun b : S => box p b.val) (fun b => box_open p b.val)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, covered hp x⟩)
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro b hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
    exact u.property
  · intro x hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp (sub hx)
    obtain ⟨hu', he⟩ := mem_iUnion.mp hu
    exact ⟨u.val, Finset.mem_image_of_mem _ hu', dominates he⟩

theorem mixed_distance {X : Type*} [PseudoMetricSpace X] (loss : X → ℝ)
    (lip : ∀ x y, loss x - loss y ≤ dist x y)
    (P P' : X) {p upper : ℝ} (move : dist P P' ≤ p) (bound : loss P' ≤ upper) :
    loss P ≤ upper + p := by
  linarith [lip P P']

end CHSH.Quantum.Shared.Transfer
