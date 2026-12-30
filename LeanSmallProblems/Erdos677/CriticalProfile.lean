module

public import Mathlib

/-!
# 临界层配对的极限方程

折叠后的极限斜率为 2w，其中 t = tanh w。
用两次 Rolle 定理证明同一步长比下不能有三个不同的正解。
-/

@[expose] public section
namespace Erdos677.CriticalProfile
open Real Set

noncomputable def profile (x : ℝ) := x * (sinh x / cosh x) - log (cosh x)

noncomputable def gap (d x : ℝ) := profile (d * x) - profile x

noncomputable def slope (d x : ℝ) :=
  x * (d ^ 2 / cosh (d * x) ^ 2 - 1 / cosh x ^ 2)

theorem profile_deriv (x : ℝ) : HasDerivAt profile (x / cosh x ^ 2) x := by
  have hx := (cosh_pos x).ne'
  have h := ((hasDerivAt_id' x).mul ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) hx)).sub
    ((hasDerivAt_cosh x).log hx)
  convert h using 1
  · rfl
  rw [Pi.div_apply]
  field_simp
  linear_combination -x * cosh_sq_sub_sinh_sq x

theorem gap_deriv (d x : ℝ) : HasDerivAt (gap d) (slope d x) x := by
  have h := ((profile_deriv (d * x)).comp x ((hasDerivAt_id' x).const_mul d)).sub
    (profile_deriv x)
  convert h using 1
  · rfl
  unfold slope
  ring

theorem critical {d x : ℝ} (hd : 1 < d) (hx : 0 < x) (h : slope d x = 0) :
    d * cosh x - cosh (d * x) = 0 := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx.ne')
  have h' := (div_eq_div_iff (pow_ne_zero 2 (cosh_pos (d * x)).ne')
    (pow_ne_zero 2 (cosh_pos x).ne')).mp he
  have hz : 0 < d * cosh x + cosh (d * x) :=
    add_pos (mul_pos (by linarith) (cosh_pos x)) (cosh_pos _)
  apply (mul_eq_zero.mp (show (d * cosh x - cosh (d * x)) *
    (d * cosh x + cosh (d * x)) = 0 by linear_combination h')).resolve_right hz.ne'

theorem unique_critical {d x y : ℝ} (hd : 1 < d) (hx : 0 < x) (hxy : x < y)
    (ex : slope d x = 0) (ey : slope d y = 0) : False := by
  let F : ℝ → ℝ := fun t => d * cosh t - cosh (d * t)
  have hf (t : ℝ) : HasDerivAt F (d * sinh t - sinh (d * t) * d) t := by
    simpa [F, Pi.sub_def, Function.comp_def] using ((hasDerivAt_cosh t).const_mul d).sub
      ((hasDerivAt_cosh (d * t)).comp t ((hasDerivAt_id' t).const_mul d))
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero (f := F)
    (f' := fun t => d * sinh t - sinh (d * t) * d) hxy
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    ((critical hd hx ex).trans (critical hd (hx.trans hxy) ey).symm) (fun t _ => hf t)
  have hs := Real.sinh_strictMono (show z < d * z from lt_mul_of_one_lt_left (hx.trans hz.1) hd)
  nlinarith [mul_lt_mul_of_pos_left hs (show 0 < d by linarith)]

theorem no_three {d x y z : ℝ} (hd : 1 < d) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (e₁ : gap d x = gap d y) (e₂ : gap d y = gap d z) : False := by
  have hc : Continuous (gap d) := continuous_iff_continuousAt.mpr fun t =>
    (gap_deriv d t).continuousAt
  obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_zero (f' := slope d) hxy hc.continuousOn e₁
    (fun t _ => gap_deriv d t)
  obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_zero (f' := slope d) hyz hc.continuousOn e₂
    (fun t _ => gap_deriv d t)
  exact unique_critical hd (hx.trans_lt ha.1) (ha.2.trans hb.1) ea eb

end Erdos677.CriticalProfile
