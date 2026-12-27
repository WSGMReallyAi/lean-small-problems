module
public import LeanSmallProblems.CHSH.TripOrder

/-! # Five common measurement blocks and one vector of adjustable amplitudes -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Centered.Bundle
variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype T]

theorem act_obs {U : T → Op H} (h : ∀ i, Observable (U i)) : Observable (act U) where
  symm := Centered.Bundle.symm U (fun i => (h i).symm)
  bound w := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact sum_le_sum fun i _ => (h i).bound (w i)

omit [Fintype T] in
theorem act_comm {U V : T → Op H} (h : ∀ i, Function.Commute (U i) (V i)) :
    Function.Commute (act U) (act V) := fun w => PiLp.ext (fun i => h i (w i))

theorem act_pair {U V B C : T → Op H} {r : ℝ}
    (h : ∀ i, Spin.Pair (U i) (V i) (B i) (C i) r) :
    Spin.Pair (act U) (act V) (act B) (act C) r where
  ha := act_obs fun i => (h i).ha
  hd := act_obs fun i => (h i).hd
  hb := act_obs fun i => (h i).hb
  hc := act_obs fun i => (h i).hc
  ab := act_comm fun i => (h i).ab
  ac := act_comm fun i => (h i).ac
  db := act_comm fun i => (h i).db
  dc := act_comm fun i => (h i).dc
  bc := act_comm fun i => (h i).bc
  spin w := PiLp.ext fun i => (h i).spin (w i)

set_option synthInstance.maxSize 4096

abbrev Plan := Centered.Bundle Axis Space

def alice (n : Vec) : Op Plan := act fun a => ref (axes n a)
def first (n : Vec) : Op Plan := act fun a => bob (axes n a)
def second (n : Vec) : Op Plan := act fun a => carol (axes n a)

theorem pair_plan {n m : Vec} (hn : ⟪n, n⟫ = 1) (hm : ⟪m, m⟫ = 1) :
    Spin.Pair (alice n) (alice m) (first n) (second m) ⟪n, m⟫ := by
  apply act_pair
  intro i
  rw [← axes_gram n m i]
  exact pair_law ((axes_gram n n i).trans hn) ((axes_gram m m i).trans hm)

def vector (u v : ℝ) (k : Features) : Plan := WithLp.toLp 2 fun a => raw u v (k a)
def cost (u v : ℝ) (k : Features) := 10 * S u v + ⟪k, k⟫
def device (u v : ℝ) (k : Features) := (Real.sqrt (cost u v k))⁻¹ • vector u v k

theorem cost_pos {u v : ℝ} (h : 0 < S u v) (k : Features) : 0 < cost u v k :=
  add_pos_of_pos_of_nonneg (by positivity) real_inner_self_nonneg

theorem feature_dot (k z : Features) : ⟪k, z⟫ = ∑ i, k i * z i := by
  rw [dot_five, Fin.sum_univ_five]

theorem vector_norm (u v : ℝ) (k : Features) :
    ⟪vector u v k, vector u v k⟫ = cost u v k := by
  rw [PiLp.inner_apply]
  change (∑ i, ⟪raw u v (k i), raw u v (k i)⟫) = _
  simp only [cost, raw_norm, sum_add_distrib, sq, feature_dot, sum_const, card_univ,
    Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

variable {u v : ℝ}

theorem device_unit (h : 0 < S u v) (k : Features) :
    ⟪device u v k, device u v k⟫ = 1 := by
  rw [device, real_inner_smul_left, real_inner_smul_right, vector_norm, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt (cost_pos h k).le, inv_mul_cancel₀ (cost_pos h k).ne']

def model {I : Type*} {n : I → Vec} (hn : ∀ i, ⟪n i, n i⟫ = 1)
    (h : 0 < S u v) (k : Features) : Game Plan n where
  A i := alice (n i)
  B i := first (n i)
  C i := second (n i)
  pair i j := pair_plan (hn i) (hn j)
  state := device u v k
  unit := device_unit h k

end CHSH.Trip.W
