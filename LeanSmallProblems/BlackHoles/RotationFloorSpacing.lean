module
public import LeanSmallProblems.BlackHoles.RotationFloorGap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

/-! # Spacing restrictions for inverse mass data
The analytic inputs come from the rightmost-radius construction in
notes/rotation-floor.md. No assumption on the number of scalar fields.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSpacing
open Set Real

/-- H is a choice of radius for each requested missing mass. -/
structure Witness (B : Set ℝ) (w : ℝ) (E H : ℝ → ℝ) : Prop where
  mono : Monotone E
  floor : E 0 = w
  lip : ∀ r ≥ 0, E r - w ≤ r
  positive : ∀ m ∈ B, 0 < H m
  value : ∀ m ∈ B, E (H m) = m
  bound : ∀ m ∈ B, 2 * H m ≤ m
  flat : ∀ m ∈ B, ∀ r > H m, E r - m ≤ (r - H m) ^ 2 / r

variable {B : Set ℝ} {w : ℝ} {E H : ℝ → ℝ}

theorem ratio (d : Witness B w E H) {m : ℝ} (hm : m ∈ B) : m ≤ 2 * w := by
  linarith [d.lip (H m) (d.positive m hm).le,d.value m hm,d.bound m hm]

theorem spacing (d : Witness B w E H) {m n : ℝ} (hm : m ∈ B) (hn : n ∈ B)
    (lt : n < m) : √(m - n) ≤ 2 * (√(H m) - √(H n)) := by
  have p := d.positive m hm
  have q := d.positive n hn
  have e : H n < H m := by
    by_contra! h
    linarith [d.mono h,d.value m hm,d.value n hn]
  have a := d.flat n hn (H m) e
  rw [d.value m hm] at a
  have b := RotationFloorGap.sqrtScale (sqrt_pos.mpr q) (sqrt_le_sqrt e.le)
  rw [sq_sqrt p.le,sq_sqrt q.le] at b
  exact (sqrt_le_iff.mpr ⟨by linarith [sqrt_le_sqrt e.le], by linarith⟩)

theorem budget (d : Witness B w E H) {m : ℕ → ℝ} (hm : ∀ i, m i ∈ B)
    (lt : StrictAnti m) (n : ℕ) :
    ∑ i ∈ Finset.range n, √(m i - m (i+1)) ≤
      2 * (√(H (m 0)) - √(H (m n))) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * (√(H (m i)) - √(H (m (i+1)))) :=
      Finset.sum_le_sum fun i _ => spacing d (hm i) (hm _) (lt (Nat.lt_succ_self i))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => √(H (m i)))]

theorem necessary (d : Witness B w E H) {m : ℕ → ℝ} (hm : ∀ i, m i ∈ B)
    (lt : StrictAnti m) : Summable (fun i => √(m i - m (i+1))) := by
  apply summable_of_sum_range_le (c := 2 * √(H (m 0))) (fun _ => sqrt_nonneg _)
  intro n
  linarith [budget d hm lt n,sqrt_nonneg (H (m n))]

theorem reciprocalGap {a w x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    √a / (x + 1) ≤ √((w + a / x) - (w + a / (x + 1))) := by
  rw [← sqrt_sq (show 0 ≤ √a / (x+1) by positivity),div_pow,sq_sqrt ha.le]
  apply sqrt_le_sqrt
  field_simp
  nlinarith

theorem noReciprocal (d : Witness B w E H) {a b : ℝ} (ha : 0 < a) :
    ¬ ∀ i : ℕ, b + a / ((i : ℝ) + 1) ∈ B := by
  intro all
  let m (i : ℕ) := b + a / ((i : ℝ)+1)
  have anti : StrictAnti m := by
    intro i j lt
    unfold m
    exact add_lt_add_right (div_lt_div_of_pos_left ha (by positivity) (by gcongr)) _
  have h := (necessary d all anti).div_const (√a)
  have s : Summable (fun i : ℕ => 1 / ((i : ℝ) + 2)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) ?_ h
    intro i
    rw [le_div_iff₀ (by positivity : 0 < √a)]
    have k := reciprocalGap (w := b) ha (show 0 < (i : ℝ) + 1 by positivity)
    rw [show (i : ℝ)+1+1 = (i : ℝ)+2 by ring] at k
    simpa [m, Nat.cast_add,show (i : ℝ)+1+1 = (i : ℝ)+2 by ring,div_eq_mul_inv,mul_comm] using k
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  simpa using s

end RotationFloorSpacing
