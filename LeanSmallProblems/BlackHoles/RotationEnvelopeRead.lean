module
public import LeanSmallProblems.BlackHoles.RotationWorkScale

/-! # Reading rotating work from a static energy enclosure

Existence of smooth or differentiable branches is not needed. The lower
comparisons discard all magnetic and twist terms. The inputs U,L,R
can be obtained from the static Taylor algorithm and the spin penalty.
-/
@[expose] public section
noncomputable section
namespace RotationEnvelopeRead

/-- Plus and minus tests for one electric charge squared. -/
theorem static_barrier {t e b u m L R : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 0 ≤ b) (hm : m ≤ u)
    (hp : L ≤ m - b + t * e) (hn : R ≤ m - b - t * e) :
    (L-u)/t ≤ e-b ∧ e-b ≤ (u-R)/t := by
  rw [div_le_iff₀ ht, le_div_iff₀ ht]
  constructor <;> nlinarith

/-- Tight interval for a positive numerator normalized by the sum of
itself and the other components. No independence is assumed. -/
theorem ratio {x y l u L U : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hx : l ≤ x) (hx' : x ≤ u) (hy : L ≤ y) (hy' : y ≤ U) :
    l / (l + U) ≤ x / (x + y) ∧ x / (x + y) ≤ u / (u + L) := by
  have a := hl.trans_le hx
  have b := hL.trans hy
  have c := a.trans_le hx'
  have d := b.trans hy'
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul hx hy' b a.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul hx' hy hL c.le]

/-- Finite approximation of all components by a common total cap.
If every component is lower semicontinuous, the total cap forces
convergence of each component at a minimizer. -/
theorem no_loss {ι : Type*} [Fintype ι] {e B : ι → ℝ} (h : ∀ i, e i ≤ B i)
    (hs : ∑ i, B i ≤ ∑ i, e i) (i : ι) : B i = e i := by
  by_contra hn
  exact (not_lt_of_ge hs) (Finset.sum_lt_sum (fun j _ => h j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) (Ne.symm hn)⟩)

end RotationEnvelopeRead
