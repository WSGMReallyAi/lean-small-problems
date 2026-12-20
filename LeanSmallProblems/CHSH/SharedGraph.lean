module
public import LeanSmallProblems.CHSH.SharedLoss

/-! # A graph obstruction for joint prediction

A ternary calibration forces the compression identity. For one guessed
pair of outcomes we can then replace one projection by the complement of
the other at a controlled cost. Commuting, conflict-free projections obey
every weighted independent set inequality.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Graph
open Spin Reverse
variable {H I B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cubic {X Y : Op H} (comm : Function.Commute X Y)
    (w : H) (eq : X w = Y w) {s : ℝ} (hy : ∀ z, Y (Y (Y z)) = s • Y z) :
    X (X (X w)) = s • X w := by
  rw [eq, comm w, eq, comm (Y w), comm w, eq, hy]

theorem residual {P Q : Op H} (p : Projection P) (q : Projection Q)
    {t : ℝ} (v : H) (h : (P - Q) ((P - Q) ((P - Q) v)) = (1 - t) • (P - Q) v) :
    P (Q (P v)) - t • P v = Q (P (Q v)) - t • Q v := by
  simp only [LinearMap.sub_apply, map_sub, p.idem, q.idem, sub_smul, one_smul, smul_sub] at h
  apply sub_eq_zero.mp
  linear_combination (norm := module) -h

lemma residual_sq {P Q : Op H} (p : Projection P) (q : Projection Q)
    {t : ℝ} (v : H) (h : P (Q (P v)) - t • P v = Q (P (Q v)) - t • Q v) :
    let z := P (Q (P v)) - t • P v
    ⟪z, z⟫ = (1 - t) * ⟪z, v⟫ := by
  intro z
  have hp : P z = z := by simp only [z, map_sub, map_smul, p.idem]
  have hq : Q z = z := by unfold z; rw [h, map_sub, map_smul, q.idem, q.idem]
  calc
    _ = ⟪z, P (Q (P v)) - t • P v⟫ := rfl
    _ = _ := by
      rw [inner_sub_right, real_inner_smul_right, ← p.sym, hp, ← q.sym, hq, ← p.sym, hp]
      ring

theorem calibrate [Fintype B] {P : Op H} (p : Projection P) (Q : B → Op H)
    (q : ∀ b, Projection (Q b)) (total : ∀ z, ∑ b, Q b z = z)
    {t : ℝ} (scale : (Fintype.card B : ℝ) * t = 1)
    (v : H) (h : ∀ b, (P - Q b) ((P - Q b) ((P - Q b) v)) = (1 - t) • (P - Q b) v) :
    ∀ b, P (Q b (P v)) = t • P v := by
  let z := fun b => P (Q b (P v)) - t • P v
  have zero : ∑ b, z b = 0 := by
    unfold z
    rw [sum_sub_distrib, ← map_sum, total, p.idem, sum_const, card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, scale, one_smul, sub_self]
  have e (b : B) : ⟪z b, z b⟫ = (1 - t) * ⟪z b, v⟫ :=
    residual_sq p (q b) v (residual p (q b) v (h b))
  have hz : ∑ b, ⟪z b, z b⟫ = 0 := by
    simp only [e, ← mul_sum, ← sum_inner, zero, inner_zero_left, mul_zero]
  intro b
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp hz b (mem_univ b)))

lemma overlap_sq {P Q : Op H} (p : Projection P) (q : Projection Q)
    {s : ℝ} (h : ∀ v, P (Q (P v)) = s ^ 2 • P v) (v : H) :
    ‖Q (P v)‖ ^ 2 = s ^ 2 * ‖P v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, q.sym, q.idem, p.sym, h, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq, p.sym, p.idem]

theorem round_edge {P Q : Op H} (p : Projection P) (q : Projection Q)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ v, P (Q (P v)) = s ^ 2 • P v) (v : H) :
    ⟪v, Q v⟫ ≤ ⟪v, v - P v⟫ + s * ⟪v, v⟫ := by
  have e : ‖Q (P v)‖ = s * ‖P v‖ := by
    have u := overlap_sq p q h v
    rw [← mul_pow] at u
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp u
  have bd := real_inner_le_norm (Q (P v)) (Q v)
  rw [e, q.sym, q.idem] at bd
  have a : 2 * ⟪P v, Q v⟫ ≤ s * (⟪v, P v⟫ + ⟪v, Q v⟫) := by
    have r := mul_nonneg hs (sq_nonneg (‖P v‖ - ‖Q v‖))
    rw [sub_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      p.sym, q.sym, p.idem, q.idem] at r
    linarith
  have cs := real_inner_mul_inner_self_le v (P v + Q v)
  rw [inner_add_right, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (P v) (Q v), p.sym v (P v), p.idem, q.sym v (Q v), q.idem] at cs
  rw [inner_sub_right]
  have nn : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
  by_contra! bad
  have pos : 0 < ⟪v, P v⟫ + ⟪v, Q v⟫ := by linarith [mul_nonneg hs nn]
  have big := mul_lt_mul_of_pos_right bad pos
  linarith [mul_le_mul_of_nonneg_left a nn]

/-- Split by one commuting projection at a time. No dimension assumption. -/
theorem split (P : I → Op H) (pr : ∀ i, Projection (P i))
    (cross : ∀ i j, Function.Commute (P i) (P j)) (F : H → ℝ)
    (add : ∀ i v, F v = F (P i v) + F (v - P i v)) (S : Finset I)
    (h : ∀ v, (∀ i ∈ S, P i v = v ∨ P i v = 0) → F v ≤ 0) :
    ∀ v, F v ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun v => h v (by simp)
  | @insert i S hi ih =>
    apply ih
    intro v hv
    rw [add i v]
    apply add_nonpos
    · apply h
      intro j hj
      rcases mem_insert.mp hj with rfl | hs
      · exact Or.inl ((pr j).idem v)
      rw [cross j i v]
      rcases hv j hs with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e, map_zero])
    · apply h
      intro j hj
      rw [map_sub]
      rcases mem_insert.mp hj with rfl | hs
      · exact Or.inr (by rw [(pr j).idem, sub_self])
      rw [cross j i v]
      rcases hv j hs with e | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (by rw [e, map_zero, sub_zero])

lemma split_form {P T : Op H} (p : Projection P) (h : Function.Commute T P) (v : H) :
    ⟪v, T v⟫ = ⟪P v, T (P v)⟫ + ⟪v - P v, T (v - P v)⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h v,
    p.sym v (P (T v)), p.idem, p.sym v (T v)]
  ring

def Free (edge : I → I → Prop) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ edge i j

theorem weighted [Fintype I] (edge : I → I → Prop) (w : I → ℝ) (L : ℝ)
    (bound : ∀ S : Finset I, Free edge S → ∑ i ∈ S, w i ≤ L)
    (P : I → Op H) (pr : ∀ i, Projection (P i))
    (cross : ∀ i j, Function.Commute (P i) (P j))
    (exclude : ∀ i j, edge i j → ∀ v, P i (P j v) = 0) (v : H) :
    ∑ i, w i * ⟪v, P i v⟫ ≤ L * ⟪v, v⟫ := by
  classical
  let F := fun x : H => ∑ i, w i * ⟪x, P i x⟫ - L * ⟪x, x⟫
  have add (i : I) (x : H) : F x = F (P i x) + F (x - P i x) := by
    have norm : ⟪x, x⟫ = ⟪P i x, P i x⟫ + ⟪x - P i x, x - P i x⟫ :=
      split_form (T := LinearMap.id) (pr i) (fun _ => rfl) x
    have e (j : I) (_ : j ∈ univ) :
        w j * ⟪x, P j x⟫ =
          w j * ⟪P i x, P j (P i x)⟫ + w j * ⟪x - P i x, P j (x - P i x)⟫ := by
      rw [split_form (pr i) (cross j i) x, mul_add]
    unfold F
    rw [sum_congr rfl e, sum_add_distrib, norm]
    ring
  apply sub_nonpos.mp
  refine split P pr cross F add univ ?_ v
  intro x hx
  by_cases zero : x = 0
  · simp [F, zero]
  let S := univ.filter (fun i => P i x = x)
  have ok : Free edge S := by
    intro i hi j hj hij
    have e := exclude i j hij x
    rw [(mem_filter.mp hj).2, (mem_filter.mp hi).2] at e
    exact zero e
  have val : ∑ i, w i * ⟪x, P i x⟫ = (∑ i ∈ S, w i) * ⟪x, x⟫ := by
    unfold S
    rw [sum_filter, sum_mul]
    apply sum_congr rfl
    intro i hi
    split
    next h => rw [h]
    next h => rw [(hx i hi).resolve_left h, inner_zero_right, mul_zero, zero_mul]
  unfold F
  rw [val]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (bound S ok) real_inner_self_nonneg)

/-- Domination by the complementary projection persists under the other
commuting factors of the outcome tuple. -/
theorem restrict_cost {R A B' : Op H} (r : Projection R)
    (a : Function.Commute A R) (b : Function.Commute B' R)
    {s : ℝ} (hs : 0 ≤ s)
    (cost : ∀ v, ⟪v, A v⟫ ≤ ⟪v, B' v⟫ + s * ⟪v, v⟫) (v : H) :
    ⟪v, A (R v)⟫ ≤ ⟪v, B' (R v)⟫ + s * ⟪v, v⟫ := by
  have h := cost (R v)
  rw [r.sym, a v, r.idem, r.sym, b v, r.idem] at h
  have e : 0 ≤ ⟪v - R v, v - R v⟫ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, r.sym v v, r.sym v (R v), r.idem] at e
  rw [a v, b v]
  have d : ⟪R v, R v⟫ ≤ ⟪v, v⟫ := by rw [r.sym, r.idem]; linarith
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left d hs))

variable [Fintype I]

/-- A distribution on the flagged vectors of a guessed report. -/
theorem aggregate [Fintype B] (edge : I → I → Prop) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : ℝ) (bound : ∀ S : Finset I, Free edge S → ∑ i ∈ S, w i ≤ L)
    (v : B → H) (unit : ∑ z, ⟪v z, v z⟫ = 1)
    (P : B → I → Op H) (pr : ∀ z i, Projection (P z i))
    (cross : ∀ z i j, Function.Commute (P z i) (P z j))
    (exclude : ∀ z i j, edge i j → ∀ x, P z i (P z j x) = 0)
    (hit : B → I → ℝ) (err : I → ℝ)
    (cost : ∀ z i, hit z i ≤ ⟪v z, P z i (v z)⟫ + err i * ⟪v z, v z⟫) :
    ∑ i, w i * (∑ z, hit z i) ≤ L + ∑ i, w i * err i := by
  have one (z : B) (_ : z ∈ univ) :
      ∑ i, w i * hit z i ≤ (L + ∑ i, w i * err i) * ⟪v z, v z⟫ := by
    refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cost z i) (hw i))).trans ?_
    simp only [mul_add, ← mul_assoc, sum_add_distrib, add_mul, sum_mul]
    exact add_le_add (weighted edge w L bound (P z) (pr z) (cross z) (exclude z) (v z)) le_rfl
  have h := sum_le_sum one
  rw [sum_comm, ← mul_sum, unit, mul_one] at h
  simp_rw [mul_sum]
  exact h

def miss (S : Finset I) (i : I) : ℝ := by classical exact if i ∈ S then 0 else 1

def menu (edge : I → I → Prop) : Set (I → ℝ) :=
  {a | ∃ S : Finset I, Free edge S ∧ miss S = a}

/-- Every feasible error budget is a relaxation of a mixture of exact sets
iff all nonnegative weighted independent set inequalities hold. -/
theorem menu_iff (edge : I → I → Prop) (a : I → ℝ) :
    a ∈ Loss.envelope (menu edge) ↔
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∀ L : ℝ,
        (∀ S : Finset I, Free edge S → ∑ i ∈ S, w i ≤ L) →
          ∑ i, w i * (1 - a i) ≤ L := by
  classical
  have fin : (menu edge).Finite :=
    (Set.finite_range (miss (I := I))).subset (by rintro _ ⟨S,_,rfl⟩; exact ⟨S,rfl⟩)
  have ne : (menu edge).Nonempty := ⟨_,∅,by simp [Free],rfl⟩
  have eval (w : I → ℝ) (S : Finset I) :
      ∑ i, w i * miss S i = (∑ i, w i) - ∑ i ∈ S, w i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S) w]
    simp only [filter_mem_eq_inter, univ_inter]
    rw [add_comm, add_sub_cancel_right, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [miss, h]
  rw [Loss.price_test fin ne]
  constructor
  · intro test w pos L bd
    let p : (I → ℝ) →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i
    have act (x : I → ℝ) : p x = ∑ i, w i * x i := by simp [p]
    have mono : Monotone p := by
      intro x y h
      rw [act, act]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (pos i)
    have hb : ∀ y ∈ menu edge, (∑ i, w i) - L ≤ p y := by
      rintro _ ⟨S,free,rfl⟩
      rw [act, eval]
      exact sub_le_sub_left (bd S free) _
    have h := test p mono _ hb
    rw [act] at h
    simp only [mul_sub, mul_one, sum_sub_distrib]
    linarith
  · intro test p mono b hb
    let e (i : I) := fun j : I => if j = i then (1 : ℝ) else 0
    let w (i : I) := p (e i)
    have pos (i : I) : 0 ≤ w i := by
      have h : (0 : I → ℝ) ≤ e i := fun j => by unfold e; split <;> norm_num
      simpa [w] using mono h
    have act (x : I → ℝ) : p x = ∑ i, w i * x i := by
      have eq : ∑ i, x i • e i = x := by ext j; simp [e, Finset.sum_apply]
      simpa [map_sum, w, mul_comm] using congrArg p eq.symm
    have h := test w pos ((∑ i, w i) - b) (by
      intro S free
      have v := hb _ ⟨S, free, rfl⟩
      rw [act, eval] at v
      linarith)
    simp only [mul_sub, mul_one, sum_sub_distrib] at h
    rw [act]
    linarith

end CHSH.Quantum.Shared.Graph
