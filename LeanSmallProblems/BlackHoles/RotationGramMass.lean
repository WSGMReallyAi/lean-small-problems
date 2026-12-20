module
public import LeanSmallProblems.BlackHoles.RotationBalance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Mass comparison for positive semidefinite changes of the coupling Gram matrix -/
@[expose] public section
noncomputable section
namespace RotationGramMass
open Set

variable {I A K : Type*} [Fintype I] [Fintype A] [Fintype K]

def channel (a : I → A → ℝ) (v : I → ℝ) (j : A) := ∑ i, a i j * v i

def change (a b : I → A → ℝ) (v : I → ℝ) :=
  ∑ j, 2 * channel a v j * channel b v j

def psd (a b : I → A → ℝ) := ∀ v, 0 ≤ change a b v

theorem gram (a b : I → A → ℝ) (v : I → ℝ) :
    change a b v =
    ∑ i, ∑ k, (∑ j, (a i j * b k j + b i j * a k j)) * v i * v k := by
  simp only [Finset.sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show 2 * channel a v j * channel b v j =
      channel a v j * channel b v j + channel b v j * channel a v j by ring]
  simp only [channel, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Weak scalar equation in any finite orthonormal test space containing the scalars.
The mass derivative comes from the extended first law at fixed area, J and charges. -/
structure Law (a b : I → A → ℝ) (v : K → I → ℝ) (s : K → A → ℝ)
    (c m : ℝ) : Prop where
  pos : 0 < c
  weak : ∀ k j, s k j = channel a (v k) j
  first : m = -c * ∑ k, ∑ j, s k j * channel b (v k) j

variable {a b : I → A → ℝ} {v : K → I → ℝ} {s : K → A → ℝ} {c m : ℝ}

theorem factor (h : Law a b v s c m) :
    m = -(c / 2) * ∑ k, change a b (v k) := by
  rw [h.first, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [change, Finset.mul_sum, h.weak]
  apply Finset.sum_congr rfl
  intros
  ring

theorem comparison (h : Law a b v s c m) (hp : psd a b) : m ≤ 0 := by
  rw [factor h]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.pos])
    (Finset.sum_nonneg fun k _ => hp _)

theorem strict_iff (h : Law a b v s c m) (hp : psd a b) :
    m < 0 ↔ ∃ k, 0 < change a b (v k) := by
  rw [factor h, neg_mul, neg_neg_iff_pos, mul_pos_iff_of_pos_left (half_pos h.pos)]
  exact Finset.sum_pos_iff_of_nonneg (fun k _ => hp (v k)) |>.trans (by simp)

theorem ray (h : Law a b v s c m) {t : ℝ} (hr : ∀ i j, a i j = t * b i j) :
    t * m = -c * ∑ k, ∑ j, (s k j) ^ 2 := by
  have hs (k : K) (j : A) : s k j = t * channel b (v k) j := by
    rw [h.weak]
    simp only [channel, hr, mul_assoc, Finset.mul_sum]
  rw [h.first, mul_left_comm]
  congr 1
  simp only [Finset.mul_sum, hs, sq]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intros
  ring

theorem antitone {M : ℝ → ℝ} {U : Set ℝ} (hc : Convex ℝ U) (hm : ContinuousOn M U)
    (hl : ∀ t ∈ interior U, ∃ (a b : I → A → ℝ) (v : K → I → ℝ)
      (s : K → A → ℝ) (c m : ℝ), HasDerivAt M m t ∧ Law a b v s c m ∧ psd a b) :
    AntitoneOn M U := by
  apply antitoneOn_of_deriv_nonpos hc hm
  · intro t ht
    obtain ⟨_,_,_,_,_,_,hd,_⟩ := hl t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_,_,_,_,_,_,hd,h,hp⟩ := hl t ht
    rw [hd.deriv]
    exact comparison h hp

end RotationGramMass
