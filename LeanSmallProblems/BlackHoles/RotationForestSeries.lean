module
public import LeanSmallProblems.BlackHoles.RotationForest
public import LeanSmallProblems.BlackHoles.RotationSeries

/-! # Recursive universal coefficients and a quantitative comparison after moment matching -/
@[expose] public section
noncomputable section
namespace RotationForestSeries
open RotationForest RotationSeries Finset

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite expressions of homogeneous edge count, with a separate degree-one input. -/
inductive Layer (atom : Expr → E → X) (clock : X) : ℕ → X → Prop where
  | zero (n) : Layer atom clock n 0
  | input : Layer atom clock 1 clock
  | basic (w : Expr) (e : E) : Layer atom clock (degree w) (atom w e)
  | add {n x y} : Layer atom clock n x → Layer atom clock n y → Layer atom clock n (x + y)
  | scale {n x} (r : ℝ) : Layer atom clock n x → Layer atom clock n (r • x)

variable {atom : Expr → E → X} {clock : X} {P : Series X} {e : X}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_layer {n : ℕ} {J : Type*} (s : Finset J) (f : J → X)
    (h : ∀ j ∈ s, Layer atom clock n (f j)) : Layer atom clock n (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Layer.zero (atom := atom) (clock := clock) n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

structure Graded (atom : Expr → E → X) (clock : X) (P : Series X) (e : X) : Prop where
  start : Layer atom clock 1 e
  step : ∀ (k : ℕ), 2 ≤ k → ∀ (d : Fin k → ℕ) (v : Fin k → X),
    (∀ j, 0 < d j) → (∀ j, Layer atom clock (d j) (v j)) →
    Layer atom clock (deg d) (P k v)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem coefficients (h : Graded atom clock P e) (n : ℕ) :
    Layer atom clock n (coeff P e n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_recurs P e n]
    apply Layer.add
    · split
      · subst n
        exact h.start
      · exact Layer.zero _
    · apply sum_layer
      intro k hk
      unfold term
      apply sum_layer
      intro d hd
      have hh := h.step k (mem_Icc.mp hk).1 d (fun j => coeff P e (d j))
        (fun j => (mem_box.mp (mem_filter.mp hd).1 j).1)
        (fun j => ih _ (part_lt ⟨d,hd⟩ j))
      rwa [(mem_filter.mp hd).2] at hh

variable {A : Type} [Fintype A]

/-- A common observable of a model, with no dependence on the clock coordinate. -/
structure Reads (m : Model A) (atom : Expr → E → X) (clock : X)
    (R : X →L[ℝ] E) : Prop where
  bound : ∀ x, ‖R x‖ ≤ ‖x‖
  input : R clock = 0
  basic : ∀ w v, R (atom w v) = mean m (eval m w) • v

variable {m s : Model A} {R S : X →L[ℝ] E} {n : ℕ}

theorem agreement (hr : Reads m atom clock R) (hs : Reads s atom clock S)
    (h : Match m s n) {k : ℕ} {x : X} (hx : Layer atom clock k x) (hk : k ≤ n) :
    R x = S x := by
  induction hx with
  | zero => simp
  | input => rw [hr.input, hs.input]
  | basic w v => rw [hr.basic, hs.basic, moment h w hk]
  | add _ _ ih ig => rw [map_add, map_add, ih hk, ig hk]
  | scale r _ ih => rw [map_smul, map_smul, ih hk]

theorem jet (h : Graded atom clock P e) (hr : Reads m atom clock R)
    (hs : Reads s atom clock S) (hm : Match m s n) (t : ℝ) :
    R (trunc (coeff P e) t n) = S (trunc (coeff P e) t n) := by
  unfold trunc
  rw [map_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  exact agreement hr hs hm ((coefficients h i).scale _) (mem_Icc.mp hi).2

/-- The same radius and error estimate for any two finite models. -/
theorem transfer_limit [CompleteSpace X] (h : Graded atom clock P e)
    (hr : Reads m atom clock R) (hs : Reads s atom clock S) (hm : Match m s n)
    {L r t : ℝ} (hL : 0 < L) (hp : ∀ k, 2 ≤ k → ‖P k‖ ≤ L ^ (k - 1))
    (hrp : 0 < r) (he : r * ‖e‖ ≤ 1 / (6 * L)) (ht : |t| < r) :
    let u := value (coeff P e) t
    Summable (fun j => ‖t ^ j • coeff P e j‖) ∧
      u = t • e + ∑' k, force P u k ∧
      ‖R u - S u‖ ≤ 2 * ((|t| / r) ^ (n + 1) * (1 / (4 * L))) := by
  obtain ⟨ha,_,_,hu,hb⟩ := all_orders P e hL hp hrp he ht
  refine ⟨ha,hu,?_⟩
  let u := value (coeff P e) t
  let v := trunc (coeff P e) t n
  have hv : R v = S v := jet h hr hs hm t
  have hi : R u - S u = R (u-v) - S (u-v) := by rw [map_sub, map_sub, hv]; abel
  change ‖R u - S u‖ ≤ _
  rw [hi, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((hr.bound _).trans (hb n)) ((hs.bound _).trans (hb n)))

end RotationForestSeries
