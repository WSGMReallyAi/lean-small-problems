module

public import LeanSmallProblems.CHSH.SpinSkew

/-! # Two opposite Bell filters with an exactly computable transition -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin Tilt

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Bell E H)
  {r h k e : E} {a b : ℝ}

def twist (h k : E) := (s.C h).comp (s.C k)

lemma twist_skew (hh : ⟪h, h⟫ ≤ 1) (hk : ⟪h, k⟫ = 0) (kk : ⟪k, k⟫ = 1) :
    Skew (twist s h k) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪s.C h (s.C k x), y⟫ = -⟪x, s.C h (s.C k y)⟫
    rw [s.hc.sym h, s.hc.sym k, swap s.hc hk y, inner_neg_right, neg_neg]
  exact ((cliff_obs s.hc hh).bound (s.C k x)).trans ((cliff_obs s.hc kk.le).bound x)

lemma left (p h k : E) : Function.Commute (s.A p) (twist s h k) := by
  intro x
  simp only [twist, LinearMap.comp_apply, s.ac p h _, s.ac p k _]

lemma right {p : E} (ph : ⟪p, h⟫ = 0) (pk : ⟪p, k⟫ = 0) :
    Function.Commute (s.C p) (twist s h k) := by
  intro x
  simp only [twist, LinearMap.comp_apply, swap s.hc ph, swap s.hc pk, map_neg, neg_neg]

lemma transition (sk : Skew (twist s h k)) (rk : ⟪r, k⟫ = 0) (p : E) :
    ⟪s.A p (s.A r s.w), twist s h k s.w⟫ = ⟪r, h⟫ * ⟪p, k⟫ := by
  have f := flip_entry sk (s.ha.sym p) (left s p h k) s.w (s.A r s.w)
  have eq := s.hc.anti r h (s.C k s.w)
  rw [swap s.hc rk, map_neg, ← sub_eq_add_neg] at eq
  have move : ⟪s.A p (s.A r s.w), twist s h k s.w⟫ =
      ⟪s.A p s.w, s.C r (s.C h (s.C k s.w))⟫ := by
    rw [← s.same r, s.ac p r s.w, s.hc.sym r]
    rfl
  have t := congrArg (fun z => ⟪s.A p s.w, z⟫) eq
  simp only [inner_sub_right, real_inner_smul_right, s.same k, s.gram] at t
  have l : s.C h (s.C k (s.A r s.w)) = s.C h (s.C k (s.C r s.w)) := by rw [s.same]
  change ⟪s.A p s.w, s.C h (s.C k (s.A r s.w))⟫ = _ at f
  rw [l] at f
  rw [← s.same k] at t
  linarith only [move, f, t]

lemma opposite (sk : Skew (twist s h k)) (rk : ⟪r, k⟫ = 0) (p : E)
    (ab : 2 * a * b = 1) :
    ⟪s.A p (s.state r a b), twist s h k (s.state (-r) a b)⟫ = ⟪r, h⟫ * ⟪p, k⟫ := by
  have f := flip_entry sk (s.ha.sym p) (left s p h k)
  have zero (x) : ⟪s.A p x, twist s h k x⟫ = 0 := by linarith only [f x x]
  simp only [Bell.state, map_add, map_smul, map_neg, LinearMap.neg_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_right,
    zero, f s.w (s.A r s.w), transition s sk rk p]
  linarith only [congrArg (fun z => z * (⟪r, h⟫ * ⟪p, k⟫)) ab]

def filterAxis (e h : E) := h - (2 / 5 * ⟪e, h⟫) • e
def radius (e : E) := (4 / 5 : ℝ) • e
def c₀ := √(4 / 5)
def c₁ := (2 * c₀)⁻¹

lemma coeff : 2 * c₀ * c₁ = 1 ∧ c₀ ^ 2 = 4 / 5 ∧ c₁ ^ 2 = 5 / 16 := by
  have eq : c₀ ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
  unfold c₁
  rw [mul_inv_cancel₀ (by unfold c₀; positivity), inv_pow, mul_pow, eq]
  norm_num

lemma norm_radius (he : ⟪e, e⟫ = 1) :
    c₀ ^ 2 + c₁ ^ 2 * ⟪radius e, radius e⟫ = 1 := by
  rw [coeff.2.1, coeff.2.2, radius, real_inner_smul_left, real_inner_smul_right, he]
  norm_num

def axis (e u : E) := Bell.corr (radius e) u c₀ c₁

lemma axis_neg (e u : E) :
    Bell.corr (-radius e) u c₀ c₁ = axis e u := by
  simp only [axis, Bell.corr, inner_neg_left, inner_neg_right, neg_neg, mul_neg, neg_smul,
    smul_neg]

lemma axis_left {u : E} (he : ⟪e, e⟫ = 1) (uh : ⟪u, h⟫ = 0) :
    ⟪axis e u, filterAxis e h⟫ = 0 := by
  simp only [axis, Bell.corr, radius, filterAxis, coeff.2.1, coeff.2.2, inner_add_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, uh, he]
  ring

lemma axis_right {u : E} (ek : ⟪e, k⟫ = 0) (uk : ⟪u, k⟫ = 0) :
    ⟪axis e u, k⟫ = 0 := by
  simp only [axis, Bell.corr, radius, inner_add_left, real_inner_smul_left, uk, ek]
  ring

lemma filter_norm (he : ⟪e, e⟫ = 1) (hh : ⟪h, h⟫ = 1) :
    ⟪filterAxis e h, filterAxis e h⟫ ≤ 1 := by
  simp only [filterAxis, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hh, he, real_inner_comm e h]
  nlinarith [sq_nonneg ⟪e, h⟫]

end CHSH.Quantum.Coherent
