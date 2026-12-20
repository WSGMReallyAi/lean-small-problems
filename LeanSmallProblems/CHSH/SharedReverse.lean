module
public import LeanSmallProblems.CHSH.SharedCopies

/-! # Comparing a sequential measurement with the opposite copies in reverse

All vector estimates apply to unnormalized input, so they can be summed over
the outputs of a further measurement. The two families commute across sides.
No compatibility on either individual side is assumed.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Reverse
open Spin

variable {H I B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B]

structure Projection (T : Op H) : Prop where
  sym : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫
  idem : ∀ x, T (T x) = T x

/-- One step of the overlap version of the quantum union bound. -/
lemma step {T : Op H} (h : Projection T) (v x : H) :
    4 * ⟪v, x⟫ - ⟪x, x⟫ ≤
      4 * ⟪v, T x⟫ - ⟪T x, T x⟫ + 4 * ‖v - T v‖ ^ 2 := by
  have a : 0 ≤ ⟪(x - T x) - (2 : ℝ) • (v - T v), (x - T x) - (2 : ℝ) • (v - T v)⟫ :=
    real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h.sym, h.idem, map_smul, map_sub] at a
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, h.sym, h.idem]
  linarith [real_inner_comm x v, real_inner_comm x (T v), h.sym v x]

def cascade (T : I → Op H) : List I → Op H
  | [] => LinearMap.id
  | i :: l => (cascade T l).comp (T i)

def loss (T : I → Op H) (v : H) (l : List I) : ℝ :=
  (l.map fun i => ‖v - T i v‖ ^ 2).sum

theorem overlap {T : I → Op H} (h : ∀ i, Projection (T i)) (v : H) (l : List I) :
    2 * ⟪v, v⟫ - 2 * ⟪cascade T l v, v⟫ ≤ 4 * loss T v l := by
  have bound (x : H) (w : List I) :
      4 * ⟪v, x⟫ - ⟪x, x⟫ ≤ 4 * ⟪v, cascade T w x⟫ -
        ⟪cascade T w x, cascade T w x⟫ + 4 * loss T v w := by
    induction w generalizing x with
    | nil => simp [cascade, loss]
    | cons i w ih =>
      simp only [cascade, LinearMap.comp_apply, loss, List.map_cons, List.sum_cons]
      have a := ih (T i x)
      unfold loss at a
      linarith [step (h i) v x]
  have z : 0 ≤ ⟪v - cascade T l v, v - cascade T l v⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right] at z
  linarith [bound v l, real_inner_comm v (cascade T l v)]

structure Menu (H I B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B] where
  P : I → B → Op H
  M : I → B → Op H
  left : ∀ i b, Projection (P i b)
  right : ∀ i b, Projection (M i b)
  cross : ∀ i b j c, Function.Commute (P i b) (M j c)
  ortho : ∀ i b c, b ≠ c → ∀ v, P i b (P i c v) = 0
  sumP : ∀ i v, ∑ b, P i b v = v
  sumM : ∀ i v, ∑ b, M i b v = v

namespace Menu
variable (R : Menu H I B)

def agree (i : I) : Op H := ∑ b, (R.M i b).comp (R.P i b)

lemma apply_agree (i : I) (x : H) : R.agree i x = ∑ b, R.M i b (R.P i b x) := by
  simp [agree, LinearMap.sum_apply]

lemma proj (i : I) : Projection (R.agree i) := by
  constructor
  · intro x y
    rw [apply_agree, apply_agree, sum_inner, inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [(R.right i b).sym, (R.left i b).sym, R.cross i b i b y]
  · intro x
    classical
    rw [apply_agree, apply_agree]
    refine sum_congr rfl fun b _ => ?_
    rw [map_sum, sum_eq_single b]
    · rw [R.cross i b i b, (R.left i b).idem, (R.right i b).idem]
    · intro c _ ne
      rw [R.cross i b i c, R.ortho i b c ne.symm, map_zero]
    · simp

/-- Sum a scalar functional over paired forward and reverse paths. -/
def paths : List I → (Op H → Op H → ℝ) → ℝ
  | [], f => f LinearMap.id LinearMap.id
  | i :: l, f => ∑ b, paths l fun p m => f (p.comp (R.P i b)) ((R.M i b).comp m)

lemma congr_paths (l : List I) (f g : Op H → Op H → ℝ)
    (h : ∀ p m : Op H, (∀ i b, Function.Commute p (R.M i b)) → f p m = g p m) :
    R.paths l f = R.paths l g := by
  induction l generalizing f g with
  | nil => exact h _ _ (fun _ _ _ => rfl)
  | cons i l ih =>
    rw [paths, paths]
    refine sum_congr rfl fun b _ => ih _ _ fun p m hp => h _ _ ?_
    intro j c x
    simp only [LinearMap.comp_apply, R.cross i b j c x, hp j c (R.P i b x)]

theorem pairing (l : List I) (x y : H) :
    R.paths l (fun p m => ⟪p x, m y⟫) = ⟪cascade R.agree l x, y⟫ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [paths, cascade, LinearMap.comp_apply, apply_agree, map_sum, sum_inner]
    refine sum_congr rfl fun b _ => ?_
    rw [← ih]
    apply R.congr_paths
    intro p m hp
    simp only [LinearMap.comp_apply]
    rw [← (R.right i b).sym, hp i b]

lemma energy {A : B → Op H} (h : ∀ b, Projection (A b)) (e : ∀ x, ∑ b, A b x = x) (x : H) :
    ∑ b, ⟪A b x, A b x⟫ = ⟪x, x⟫ := by
  simp_rw [fun b => (h b).sym x (A b x), fun b => (h b).idem x]
  rw [← inner_sum, e]

lemma sum_paths {J : Type*} [Fintype J] (l : List I) (f : J → Op H → Op H → ℝ) :
    R.paths l (fun p m => ∑ j, f j p m) = ∑ j, R.paths l (f j) := by
  induction l generalizing f with
  | nil => simp [paths]
  | cons i l ih =>
    simp only [paths]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => ih (fun j p m => f j (p.comp (R.P i b)) ((R.M i b).comp m))

lemma weightP (l : List I) (x : H) :
    R.paths l (fun p _ => ⟪p x, p x⟫) = ⟪x, x⟫ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [paths, LinearMap.comp_apply, ih]
    exact energy (R.left i) (R.sumP i) x

lemma weightM (l : List I) (x : H) :
    R.paths l (fun _ m => ⟪m x, m x⟫) = ⟪x, x⟫ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [paths, LinearMap.comp_apply]
    rw [← R.sum_paths l (fun b _ m => ⟪R.M i b (m x), R.M i b (m x)⟫)]
    simp_rw [energy (R.right i) (R.sumM i)]
    exact ih

lemma paths_lin (l : List I) (f g h : Op H → Op H → ℝ) :
    R.paths l (fun p m => f p m + g p m - 2 * h p m) =
      R.paths l f + R.paths l g - 2 * R.paths l h := by
  induction l generalizing f g h with
  | nil => rfl
  | cons i l ih =>
    simp only [paths, mul_sum]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => ih (fun p m => f (p.comp (R.P i b)) ((R.M i b).comp m))
      (fun p m => g (p.comp (R.P i b)) ((R.M i b).comp m))
      (fun p m => h (p.comp (R.P i b)) ((R.M i b).comp m))

theorem reverse_bound (l : List I) (v : H) :
    R.paths l (fun p m => ‖p v - m v‖ ^ 2) ≤ 4 * loss R.agree v l := by
  have e (x y : H) : ‖x - y‖ ^ 2 = ⟪x, x⟫ + ⟪y, y⟫ - 2 * ⟪x, y⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [real_inner_comm x y]
  simp_rw [e]
  rw [R.paths_lin l (fun p _ => ⟪p v, p v⟫) (fun _ m => ⟪m v, m v⟫)
    (fun p m => ⟪p v, m v⟫), R.weightP, R.weightM, R.pairing, ← two_mul]
  exact overlap R.proj v l

lemma compare {J : Type*} (Q : J → Op H)
    (crossQ : ∀ a i b, Function.Commute (Q a) (R.M i b)) (l : List I) (f g h : Op H → Op H → ℝ)
    (e : ∀ p m : Op H, (∀ a, Function.Commute m (Q a)) →
      f p m ≤ 2 * g p m + 2 * h p m) :
    R.paths l f ≤ 2 * R.paths l g + 2 * R.paths l h := by
  induction l generalizing f g h with
  | nil => exact e _ _ (fun _ _ => rfl)
  | cons i l ih =>
    simp only [paths, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ih _ _ _ fun p m hm => e _ _ ?_
    intro j x
    simp only [LinearMap.comp_apply, hm j x, crossQ j i b (m x)]

/-- Commuting a whole queried context through the previously recorded
settings costs only the sum of the ordinary and conditional losses. -/
theorem prefix_bound {J : Type*} [Fintype J] (l : List I) (v : H)
    (Q : J → Op H) (projQ : ∀ a, Projection (Q a)) (sumQ : ∀ x, ∑ a, Q a x = x)
    (crossQ : ∀ a i b, Function.Commute (Q a) (R.M i b)) :
    R.paths l (fun p _ => ∑ a, ‖p (Q a v) - Q a (p v)‖ ^ 2) ≤
      8 * ((∑ a, loss R.agree (Q a v) l) + loss R.agree v l) := by
  have revQ (a : J) :
      R.paths l (fun p _ => ‖p (Q a v) - Q a (p v)‖ ^ 2) ≤
        2 * R.paths l (fun p m => ‖p (Q a v) - m (Q a v)‖ ^ 2) +
        2 * R.paths l (fun p m => ‖Q a (m v - p v)‖ ^ 2) := by
    apply R.compare Q crossQ
    intro p m hm
    have aux (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have t := parallelogram_law_with_norm ℝ x y
      linarith [sq_nonneg ‖x - y‖]
    have t := aux (p (Q a v) - m (Q a v)) (Q a (m v - p v))
    rw [map_sub] at t ⊢
    rw [← hm a v, sub_add_sub_cancel] at t
    rw [← hm a v]
    exact t
  rw [R.sum_paths l (fun a p _ => ‖p (Q a v) - Q a (p v)‖ ^ 2)]
  refine (sum_le_sum (fun a _ => revQ a)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    ← R.sum_paths l (fun a p m => ‖Q a (m v - p v)‖ ^ 2)]
  have e (x y : H) : ∑ a, ‖Q a (y - x)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq, energy projQ sumQ]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_rev]
  simp_rw [e]
  have b := sum_le_sum (s := univ) fun a _ => R.reverse_bound l (Q a v)
  rw [← mul_sum] at b
  linarith [R.reverse_bound l v]

end Menu

/-- An earlier question may use the first marginal of a joint test
chosen specifically for the current query. Its second marginal Y commutes
with the agreement projector T. -/
theorem conditional {J : Type*} [Fintype J] {T : Op H} (pr : Projection T)
    (Q Y : J → Op H) (projY : ∀ a, Projection (Y a)) (sumY : ∀ x, ∑ a, Y a x = x)
    (cm : ∀ a, Function.Commute T (Y a)) (v : H) :
    ∑ a, ‖Q a v - T (Q a v)‖ ^ 2 ≤
      2 * ‖v - T v‖ ^ 2 + 2 * ∑ a, ‖Q a v - Y a v‖ ^ 2 := by
  have contract (x : H) : ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h : 0 ≤ ⟪T x, T x⟫ := real_inner_self_nonneg
    rw [pr.sym, pr.idem] at h
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, pr.sym, pr.idem]
    linarith
  have aux (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    linarith [parallelogram_law_with_norm ℝ x y, sq_nonneg ‖x - y‖]
  have stepQ (a : J) : ‖Q a v - T (Q a v)‖ ^ 2 ≤
      2 * ‖Y a (v - T v)‖ ^ 2 + 2 * ‖Q a v - Y a v‖ ^ 2 := by
    have e : Q a v - T (Q a v) =
        Y a (v - T v) + ((Q a v - Y a v) - T (Q a v - Y a v)) := by
      rw [map_sub, map_sub, cm a v]
      abel
    rw [e]
    exact (aux _ _).trans (by linarith [contract (Q a v - Y a v)])
  refine (sum_le_sum (fun a _ => stepQ a)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [← real_inner_self_eq_norm_sq, Menu.energy projY sumY, le_refl]

omit [InnerProductSpace ℝ H] in
theorem tv_bound {J : Type*} [Fintype J] (x y : J → H)
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) (hy : ∑ j, ‖y j‖ ^ 2 = 1) :
    (∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2|) ^ 2 ≤ 4 * ∑ j, ‖x j - y j‖ ^ 2 := by
  let u := fun j => |‖x j‖ - ‖y j‖|
  let v := fun j => ‖x j‖ + ‖y j‖
  have e j : |‖x j‖ ^ 2 - ‖y j‖ ^ 2| = u j * v j := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ ‖x j‖ + ‖y j‖ by positivity), mul_comm]
  have eu : ∑ j, u j ^ 2 ≤ ∑ j, ‖x j - y j‖ ^ 2 :=
    sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have ev : ∑ j, v j ^ 2 ≤ 4 := by
    have le (j : J) : v j ^ 2 ≤ 2 * ‖x j‖ ^ 2 + 2 * ‖y j‖ ^ 2 := by
      unfold v
      nlinarith [sq_nonneg (‖x j‖ - ‖y j‖)]
    refine (sum_le_sum (fun j _ => le j)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]
    norm_num
  simp_rw [e]
  refine (sum_mul_sq_le_sq_mul_sq univ u v).trans ?_
  rw [mul_comm (4 : ℝ)]
  exact mul_le_mul eu ev (by positivity) (by positivity)


omit [InnerProductSpace ℝ H] in
/-- Compose the squared path estimate with conditional and ordinary losses. -/
theorem total {J : Type*} [Fintype J] (x y : J → H)
    (hx : ∑ j, ‖x j‖ ^ 2 = 1) (hy : ∑ j, ‖y j‖ ^ 2 = 1)
    {a b T : ℝ} (ha : a ≤ T) (hb : b ≤ 6 * T)
    (path : ∑ j, ‖x j - y j‖ ^ 2 ≤ 8 * (b + a)) :
    ((∑ j, |‖x j‖ ^ 2 - ‖y j‖ ^ 2|) / 2) ^ 2 ≤ 56 * T := by
  linarith [tv_bound x y hx hy]

/-- Scalar step in the lower bound using two tilted binary settings. -/
theorem gap {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (small : t ≤ 1 / 2)
    (e : c ^ 2 + t ^ 2 = 1) : t / 8 ≤ (c + t - 1) / 4 := by
  have h : c ≤ 1 := by nlinarith [sq_nonneg t]
  have f : c ^ 2 ≤ c := by nlinarith
  nlinarith

/-- Last step in the binary intersection estimate after squaring the two
distances to the intersection vector. -/
theorem absorb {k r : ℝ} (hr : 0 ≤ r) (h : k ^ 2 ≤ 32 * r ^ 2 + 10 * r * k) :
    k ≤ 13 * r := by
  by_contra! h'
  nlinarith [mul_pos (sub_pos.mpr h') (show 0 < k + 3 * r by linarith)]


/-- A finite output refinement of a queried measurement. The link to the
two sequential experiments is explicit in the squared-distance hypothesis. -/
theorem observed {J Z : Type*} [Fintype J] [Fintype Z] (R : Menu H I B)
    (Q : J → Op H) (Y : I → J → Op H) (v : H) (l : List I) (e : I → ℝ)
    (pq : ∀ a, Projection (Q a)) (sq : ∀ x, ∑ a, Q a x = x)
    (cq : ∀ a i b, Function.Commute (Q a) (R.M i b))
    (py : ∀ i a, Projection (Y i a)) (sy : ∀ i x, ∑ a, Y i a x = x)
    (cy : ∀ i a, Function.Commute (R.agree i) (Y i a))
    (first : ∀ i, ‖v - R.agree i v‖ ^ 2 ≤ e i)
    (second : ∀ i, ∑ a, ‖Q a v - Y i a v‖ ^ 2 ≤ 2 * e i)
    (x y : Z → H) (hx : ∑ z, ‖x z‖ ^ 2 = 1) (hy : ∑ z, ‖y z‖ ^ 2 = 1)
    (refine_dist : ∑ z, ‖x z - y z‖ ^ 2 ≤
      R.paths l (fun p _ => ∑ a, ‖p (Q a v) - Q a (p v)‖ ^ 2)) :
    ((∑ z, |‖x z‖ ^ 2 - ‖y z‖ ^ 2|) / 2) ^ 2 ≤ 56 * (l.map e).sum := by
  have h1 (w : List I) : loss R.agree v w ≤ (w.map e).sum := by
    induction w with
    | nil => simp [loss]
    | cons i w ih =>
      unfold loss at *
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (first i) ih
  have h2 (w : List I) : ∑ a, loss R.agree (Q a v) w ≤ 6 * (w.map e).sum := by
    induction w with
    | nil => simp [loss]
    | cons i w ih =>
      unfold loss at *
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, mul_add]
      refine add_le_add ?_ ih
      linarith [conditional (R.proj i) Q (Y i) (py i) (sy i) (cy i) v, first i, second i]
  exact total x y hx hy (h1 l) (h2 l) (refine_dist.trans (R.prefix_bound l v Q pq sq cq))

end CHSH.Quantum.Shared.Reverse
