module

public import LeanSmallProblems.TopKVoting.SparseEquilibrium

/-! # One scalar price for every target, with no zero-price exception -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePricing
open SparseBlock SparseCone SparseStation SparseCover SparseEquilibrium SparseStages

open scoped Classical in
def heads (n : ℕ) [NeZero n] : Schedule (Fin n) (Fin n) where
  w _ := 1/2
  p _ := (n-1:ℝ)/2
  H _ := (n-1:ℝ)/2
  act i a := i = a
  due a s := a = s
  rank _ := 0
  last := 1
  w0 _ := by norm_num
  p0 _ := by
    have : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
    linarith
  low _ := le_rfl
  high _ := Or.inr fun _ h => h
  room := le_add_of_nonneg_right (sum_nonneg fun _ _ => by norm_num)
  early _ := by decide
  after _ _ _ ha hs _ := ha.symm.trans hs
  fit a := by
    simp [mul_ite]
    linarith

theorem nonzero {d r : ℝ} (hr : 0 ≤ r) (h : SparseSlope.price d 1 r) : 0 < r := by
  refine hr.lt_of_ne fun he => ?_
  subst r
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (4*d))
  have hp : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  let _ : NeZero n := ⟨hp.ne'⟩
  have hu := (heads n).restrict h
  simp [Schedule.R,Schedule.t,Schedule.W,heads,mul_ite] at hu
  linarith only [hu,lt_of_le_of_lt (le_max_right _ _) hn]

variable {l c : ℝ}

def Bound (l c : ℝ) := ∀ B : Block,
  c * B.W ≤ B.E + B.b + ((c-1)^2/(4*l)) * B.T

theorem criterion (hl : 0 < l) : Uniform l ↔ ∃ c, 1 < c ∧ Bound l c := by
  constructor
  · intro h
    let d := 1/(4*l)
    have hd : 0 < d := by unfold d; positivity
    have he : (1:ℝ)^2/(4*d) = l := by unfold d; field_simp
    rw [← he,SparseSlope.uniform_iff hd zero_le_one] at h
    obtain ⟨r,hr,_,hp⟩ := h
    have hs := nonzero hr hp
    refine ⟨1+1/r,by linarith [one_div_pos.mpr hs],fun B => ?_⟩
    have hu := hp (B.scale hr)
    rw [SparseSlope.cost,SparseSlope.delta,Block.scale_W,Block.scale_E,Block.scale_b,
      Block.scale_T] at hu
    rw [add_sub_cancel_left]
    unfold d at hu
    field_simp at hu ⊢
    linarith only [hu]
  rintro ⟨c,hc,h⟩
  let d := (c-1)^2/(4*l)
  have h0 : 0 < c-1 := sub_pos.mpr hc
  have hd : 0 < d := by unfold d; positivity
  have he : (c-1)^2/(4*d) = l := by unfold d; field_simp
  rw [← he,SparseSlope.uniform_iff hd h0.le,← SparseSlope.price_iff]
  intro B hb
  have hh := h B
  rw [hb] at hh
  change _ ≤ _ + _ + d * B.T at hh
  linarith only [hh]

theorem certified (hl : 0 < l) : Uniform l ↔
    ∃ c : ℝ, 1 < c ∧ ∀ (B : Block) (z : Sheet B) (g : B.A → ℝ),
      Certificate B c z g → 4 * l * E B z ≤ (c-1)^2 * B.T := by
  rw [criterion hl]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  unfold Bound
  rw [SparseStation.uniform_iff (by linarith : 0 ≤ c)]
  refine forall_congr' fun B => forall_congr' fun z => ?_
  rw [certified_iff,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4*l),
    mul_comm (E B z)]
  exact exists_imp

end TopKVoting.SparsePricing
