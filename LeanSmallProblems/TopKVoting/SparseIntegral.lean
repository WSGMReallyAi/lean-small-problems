module

public import LeanSmallProblems.TopKVoting.SparseGate

/-! # Finite tail integration with real weights

Only finitely many heights occur. The increments of the positive part
at those heights give a common positive quadrature rule. An extra atom
on the right handles a shared reference allowance.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseIntegral

theorem increments (T : Finset ℝ) :
    ∃ d : ℝ → ℝ, (∀ z ∈ T, 0 ≤ d z) ∧ (∀ z ∈ T, z ≤ 0 → d z = 0) ∧
      (∀ x ∈ T, ∑ z ∈ T, (if z ≤ x then d z else 0) = max x 0) ∧
      (∀ x, (∀ z ∈ T, z ≤ x) → ∑ z ∈ T, d z ≤ max x 0) := by
  induction T using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | insert a T hlt ih =>
    obtain ⟨d,hd,hz,hx,ht⟩ := ih
    have hne : a ∉ T := fun ha => (hlt a ha).false
    let f (z : ℝ) := if z = a then max a 0 - ∑ t ∈ T, d t else d z
    have hfa : f a = max a 0 - ∑ t ∈ T, d t := ite_eq_left rfl
    have hf (z : ℝ) (h : z ∈ T) : f z = d z := ite_eq_right (hlt z h).ne
    have hs : ∑ z ∈ T, f z = ∑ z ∈ T, d z := sum_congr rfl hf
    have ha := ht a (fun z h => (hlt z h).le)
    refine ⟨f,?_,?_,?_,?_⟩
    · intro z h
      rcases mem_insert.mp h with rfl|h
      · rw [hfa]
        exact sub_nonneg.mpr ha
      rw [hf z h]
      exact hd z h
    · intro z h h0
      rcases mem_insert.mp h with rfl|h
      · rw [hfa,max_eq_right h0,sub_eq_zero]
        rw [max_eq_right h0] at ha
        exact le_antisymm (sum_nonneg hd) ha
      rw [hf z h]
      exact hz z h h0
    · intro x hx'
      rw [sum_insert hne]
      rcases mem_insert.mp hx' with rfl|h
      · rw [ite_eq_left le_rfl,hfa,show (∑ z ∈ T, if z ≤ x then f z else 0) =
            ∑ z ∈ T, f z from sum_congr rfl fun z h => ite_eq_left (hlt z h).le,hs,sub_add_cancel]
      rw [ite_eq_right (hlt x h).not_ge,zero_add,← hx x h]
      exact sum_congr rfl fun z hz => by rw [hf z hz]
    intro x hx'
    rw [sum_insert hne,hfa,hs,sub_add_cancel]
    exact max_le_max (hx' a (mem_insert_self _ _)) le_rfl

variable {A V : Type} [Fintype A] [Fintype V]

lemma integrate {T : Finset ℝ} {d : ℝ → ℝ}
    (hx : ∀ x ∈ T, ∑ z ∈ T, (if z ≤ x then d z else 0) = max x 0)
    (w X : A → ℝ) (hX : ∀ a, X a ∈ T) :
    (∑ z ∈ T, (∑ a ∈ univ.filter (fun a => z ≤ X a), w a) * d z) =
      ∑ a, w a * max (X a) 0 := by
  simp only [sum_filter,ite_mul,zero_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp only [← hx _ (hX a),mul_sum,mul_ite,mul_zero]

theorem compare (w X : A → ℝ) (v Y : V → ℝ) (h p : ℝ)
    (tail : ∀ z, 0 < z →
      (∑ a ∈ univ.filter (fun a => z ≤ X a), w a) ≤
        (∑ i ∈ univ.filter (fun i => z ≤ Y i), v i) + if z ≤ p then h else 0) :
    (∑ a, w a * max (X a) 0) ≤ (∑ i, v i * max (Y i) 0) + h * max p 0 := by
  let T := insert p (univ.image X ∪ univ.image Y)
  have hX (a : A) : X a ∈ T := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem X
    (mem_univ a)))
  have hY (i : V) : Y i ∈ T := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Y
    (mem_univ i)))
  obtain ⟨d,hd,hz,hx,_⟩ := increments T
  rw [← integrate hx w X hX,← integrate hx v Y hY,← hx p (mem_insert_self _ _),
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z ht => ?_
  rcases le_or_gt z 0 with h0|h0
  · simp [hz z ht h0]
  have he := mul_le_mul_of_nonneg_right (tail z h0) (hd z ht)
  simpa only [add_mul,ite_mul,zero_mul,mul_ite,mul_zero] using he

theorem simple (w X : A → ℝ) (v Y : V → ℝ)
    (tail : ∀ z, 0 < z →
      (∑ a ∈ univ.filter (fun a => z ≤ X a), w a) ≤
        ∑ i ∈ univ.filter (fun i => z ≤ Y i), v i) :
    (∑ a, w a * max (X a) 0) ≤ (∑ i, v i * max (Y i) 0) := by
  simpa using compare w X v Y 0 0 (fun z hz => by simpa using tail z hz)

end TopKVoting.SparseIntegral
