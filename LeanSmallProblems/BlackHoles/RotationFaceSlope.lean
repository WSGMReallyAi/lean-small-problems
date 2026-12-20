module
public import LeanSmallProblems.BlackHoles.RotationFaceProbe

/-! # Finite signed faces, necessary weights and a dual obstruction -/
@[expose] public section
noncomputable section
namespace RotationFaceSlope
open RotationFaceProbe
variable {ι : Type*} [Fintype ι]

def cost (k : ℝ) (K : ι → ι → ℝ) (l : ι → ℝ) (j : ι) :=
  k - ∑ i, l i * K i j

/-- Supporting inequalities on two rays. K is the off-diagonal part only. -/
def Rays (g : ι → ℝ) (K : ι → ι → ℝ) (k M : ℝ) (l : ι → ℝ) : Prop :=
  ∀ j, ∃ v L C B : ℝ,
    (∀ t : ℝ, 0 ≤ t → C - l j*t + cost k K l j*(shift (g j) (-t) - L + v*t) ≤ B) ∧
    (∀ t : ℝ, 0 ≤ t →
      C + (∑ i, l i)*t + cost k K l j*(shift (g j) t - L - v*t) ≤ B + M*t)

theorem column {g : ι → ℝ} {K : ι → ι → ℝ} {k M : ℝ} {l : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hl : ∀ i, 0 ≤ l i) (hm : (∑ i, l i) ≤ M)
    (hr : Rays g K k M l) (j : ι) :
    2*k ≤ g j*l j + 2*(∑ i, l i*K i j) + g j*(M - ∑ i, l i) := by
  obtain ⟨v,L,C,B,h₁,h₂⟩ := hr j
  by_cases e : 0 ≤ cost k K l j
  · have H := width (hg j) e h₁ h₂
    unfold cost at H
    linarith
  · unfold cost at e
    linarith [mul_nonneg (hg j).le (hl j), mul_nonneg (hg j).le (sub_nonneg.mpr hm)]

def Near (g : ι → ℝ) (K : ι → ι → ℝ) (k M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) ≤ M ∧
    M - (∑ i, l i) < ε ∧ Rays g K k M l

theorem certificate {g : ι → ℝ} {K : ι → ι → ℝ} {M : ℝ}
    (hg : ∀ i, 0 < g i) (hn : Near g K 1 M) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∀ j, 1 ≤ g j*l j + 2*(∑ i, l i*K i j) := by
  have hp : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun i _ => (hg i).le
  obtain ⟨l,hl,hm,he,hr⟩ := hn (1/(1+∑ i, g i)) (by positivity)
  refine ⟨l,hl,fun j => ?_⟩
  have hj : g j ≤ ∑ i, g i :=
    Finset.single_le_sum (f := g) (fun i _ => (hg i).le) (Finset.mem_univ j)
  have H := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hm)
  rw [lt_div_iff₀ (by positivity)] at he
  linarith only [H,he,hm,column hg hl hm hr j]

theorem negative_block {g : ι → ℝ} {K : ι → ι → ℝ} {M η : ℝ} {w : ι → ℝ}
    (hg : ∀ i, 0 < g i) (hn : Near g K 0 M) (hm : 0 < M) (he : 0 < η)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, g i * w i + 2 * (∑ j, w j * K i j) ≤ -η) : False := by
  let S := ∑ j, w j*g j
  have hp : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hg j).le
  obtain ⟨l,hl,hu,hd,hr⟩ := hn (η*M/(η+S)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hd
  have H : 0 ≤ ∑ j, w j * (g j*l j + 2*(∑ i, l i*K i j) + g j*(M - ∑ i, l i)) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hw j) (by linarith only [column hg hl hu hr j])
  have D := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (hl i)
  have swap : (∑ j, w j * (2 * ∑ i, l i * K i j)) =
      ∑ i, l i * (2 * ∑ j, w j * K i j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [mul_add, Finset.sum_add_distrib] at H D
  rw [swap, show (∑ j, w j * (g j * l j)) = ∑ i, l i * (g i * w i) by
    apply Finset.sum_congr rfl; intros; ring,
    show (∑ j, w j * (g j * (M - ∑ i, l i))) = S * (M - ∑ i, l i) by
      simp only [S, Finset.sum_mul, mul_assoc]] at H
  rw [← Finset.sum_mul] at D
  linarith only [hd,H,D]

theorem reduce_to_logs {g : ι → ℝ} {K : ι → ι → ℝ} {M : ℝ}
    (hg : ∀ i, 0 < g i) (hK : ∀ i j, K i j ≤ 0) (hn : Near g K 1 M) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ (u e : ι → ℝ), (∀ i, 0 ≤ e i) →
      (∀ i, 0 ≤ u i ∧ u i ≤ 2) →
      (∑ j, e j) ≤ ∑ i, c i * (g i * e i + u i * ∑ j, K i j * e j) := by
  obtain ⟨c,hc,H⟩ := certificate hg hn
  refine ⟨c,hc,fun u e he hu => RotationAxisBarrier.barrier g u c e K hc he hu ?_⟩
  intro j
  simp only [max_eq_right (neg_nonneg.mpr (hK _ _)), mul_neg, Finset.sum_neg_distrib,
    mul_left_comm (c _) (2 : ℝ), ← Finset.mul_sum]
  linarith only [H j]

end RotationFaceSlope
