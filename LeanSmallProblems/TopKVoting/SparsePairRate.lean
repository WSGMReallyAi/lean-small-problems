module

public import LeanSmallProblems.TopKVoting.SparseGraphRate

/-! # Nonlinear charges on the two ends of a symmetric edge

This is a statement about arbitrary symmetric masses. Neither the
electoral origin of the edge nor the formula for a degree is needed.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePairRate
open SparseGraphRate

def price (u : ℝ) := if u ≤ 1/2 then 2 - 1/(2*(1-u)) else 1/(2*u)

lemma score (u : ℝ) : u * price u = gain (min u (1/2)) := by
  unfold price
  split
  next hu =>
    rw [min_eq_left hu,gain]
    ring
  next hu =>
    have hu' : 0 < u := by linarith
    rw [min_eq_right (le_of_not_ge hu),gain]
    field_simp
    ring

lemma ordered {u v : ℝ} (huv : u ≤ v) (h : u + v ≤ 1) :
    2 ≤ price u + price v ∧ (2 = price u + price v ↔ u+v = 1) := by
  have hu : u ≤ 1/2 := by linarith
  have hp : 0 < 1-u := by linarith
  rw [price,price,ite_eq_left hu]
  by_cases hv : v ≤ 1/2
  · rw [ite_eq_left hv]
    have hq : 0 < 1-v := by linarith
    have h₁ : 1/(2*(1-u)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h₂ : 1/(2*(1-v)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨by linarith,?_,?_⟩
    · intro he
      have he' : 1/(2*(1-u)) = 1 := by linarith
      rw [div_eq_iff (by positivity)] at he'
      linarith
    intro he
    rw [show u = 1/2 by linarith,show v = 1/2 by linarith]
    norm_num
  rw [ite_eq_right hv]
  have hq : 0 < v := by linarith
  have h₁ : 1/(2*(1-u)) ≤ 1/(2*v) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  refine ⟨by linarith,?_,?_⟩
  · intro he
    have he' : 1/(2*(1-u)) = 1/(2*v) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at he'
    linarith
  intro he
  rw [show 1-u = v by linarith]
  ring

theorem pair {u v : ℝ} (h : u + v ≤ 1) :
    2 ≤ price u + price v ∧ (2 = price u + price v ↔ u+v = 1) := by
  rcases le_total u v with hu|hv
  · exact ordered hu h
  rw [add_comm (price u),add_comm u]
  exact ordered hv (by linarith)

/-- Among all charges with the half-unit cap on the upper branch, each
lower-branch charge is forced by the complementary degree. -/
theorem forced (f : ℝ → ℝ)
    (hp : ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ 1 → 2 ≤ f u + f v)
    (hq : ∀ t, 1 / 2 ≤ t → t ≤ 1 → t * f t ≤ 1 / 2)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) : price u ≤ f u := by
  have ht : 0 < 1-u := by linarith
  have h₁ := hp u (1-u) hu ht.le (by linarith)
  have h₂ : f (1-u) ≤ 1/(2*(1-u)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hq (1-u) (by linarith) (by linarith)]
  rw [price,ite_eq_left hu']
  linarith only [h₁,h₂]

variable {A : Type} [Fintype A]
  {x z : A → ℝ} {M : A → A → ℝ} {b c : ℝ}

theorem charge (hM : ∀ a d, 0 ≤ M a d) (hs : ∀ a d, M a d = M d a)
    (hw : ∀ a, ∑ d, M a d = x a * z a)
    (he : ∀ a d, 0 < M a d → z a + z d ≤ 1) :
    ∑ a, x a * z a ≤ ∑ a, x a * gain (min (z a) (1/2)) := by
  have hp (a d) : 2 * M a d ≤ M a d * price (z a) + M d a * price (z d) := by
    rw [← hs a d,← mul_add,mul_comm 2]
    rcases (hM a d).eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (pair (he a d hz)).1 hz.le
  have hu := sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun d _ => hp a d
  have hv : ∑ a, ∑ d, M d a * price (z d) = ∑ d, ∑ a, M d a * price (z d) :=
    sum_comm
  simp only [sum_add_distrib,← mul_sum] at hu
  rw [hv] at hu
  simp only [← sum_mul,hw,mul_assoc,score] at hu
  linarith only [hu]

theorem cap (hx : ∀ a, 0 ≤ x a) (hz : ∀ a, 0 ≤ z a)
    (hM : ∀ a d, 0 ≤ M a d) (hs : ∀ a d, M a d = M d a)
    (hw : ∀ a, ∑ d, M a d = x a * z a)
    (he : ∀ a d, 0 < M a d → z a + z d ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ t, 0 < t → t ≤ 1 / 2 →
      ∑ a ∈ univ.filter (fun a => t ≤ z a), x a ≤ b + c * (rate t - 1)) :
    (∑ a, x a * z a) ≤ b/2 + c * (constant - 1/2) := by
  refine (charge hM hs hw he).trans (estimate x _ hx
    (fun a => ⟨le_min (hz _) (by norm_num),min_le_right ..⟩) b c hb hc ?_)
  intro t h h'
  simpa only [le_min_iff,h',and_true] using ht t h h'

end TopKVoting.SparsePairRate
