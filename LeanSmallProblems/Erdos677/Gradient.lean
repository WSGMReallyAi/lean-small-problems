module

public import LeanSmallProblems.Erdos677.Distribution

/-!
# 任意维整数网格的梯度与方向整除
-/

@[expose] public section
namespace Erdos677.Gradient
open MvPolynomial Finset

variable {ι τ : Type*} [Fintype ι]

noncomputable def slope (x v : ι → ℤ) (f : MvPolynomial ι ℤ) :=
  ∑ i, eval x (pderiv i f) * v i

/-- 不用除阶乘的一阶 Taylor 余项，维数任意。 -/
theorem taylor (x v : ι → ℤ) (g : ℤ) (f : MvPolynomial ι ℤ) :
    ∃ t : ℤ, eval (fun i ↦ x i + g * v i) f =
      eval x f + g * slope x v f + g ^ 2 * t := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [slope]⟩
  | add f h hf hh =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hh
    refine ⟨s+t,?_⟩
    rw [map_add,hs,ht,map_add]
    simp only [slope,map_add,add_mul,sum_add_distrib]
    ring
  | mul_X f j hf =>
    obtain ⟨s,hs⟩ := hf
    have hd : slope x v (f * X j) = slope x v f * x j + eval x f * v j := by
      simp only [slope,pderiv_mul,pderiv_X,Pi.single_apply,map_add,map_mul,eval_X,
        apply_ite (eval x),map_one,map_zero,add_mul,sum_add_distrib,sum_mul]
      simp [mul_comm,mul_left_comm]
    refine ⟨s * (x j + g * v j) + slope x v f * v j,?_⟩
    rw [map_mul,eval_X,hs,map_mul,eval_X,hd]
    ring

theorem tangent {x v : ι → ℤ} {g : ℤ} (hg : g ≠ 0) {f : MvPolynomial ι ℤ}
    (hf : eval (fun i ↦ x i + g * v i) f = eval x f) :
    g ∣ slope x v f := by
  obtain ⟨t,ht⟩ := taylor x v g f
  refine ⟨-t, mul_left_cancel₀ hg ?_⟩
  linear_combination hf - ht

/-- 给出法向量模 D 的任意有限梯度组合，得到 gD 层整除。 -/
theorem direction {x v a : ι → ℤ} {g D : ℤ} (hg : g ≠ 0) (hd : D ∣ g)
    {s : Finset τ} {f : τ → MvPolynomial ι ℤ} (b : τ → ℤ)
    (hf : ∀ t ∈ s, eval (fun i ↦ x i + g * v i) (f t) = eval x (f t))
    (ha : ∀ i, a i ≡ ∑ t ∈ s, b t * eval x (pderiv i (f t)) [ZMOD D]) :
    g * D ∣ ∑ i, a i * ((x i + g * v i) - x i) := by
  have hh := Int.ModEq.sum (s := univ) fun i _ ↦ (ha i).mul_right (v i)
  simp only [sum_mul] at hh
  rw [sum_comm (s := univ)] at hh
  have hu : D ∣ ∑ t ∈ s, ∑ i, b t * eval x (pderiv i (f t)) * v i := by
    refine dvd_sum fun t ht ↦ ?_
    simp_rw [mul_assoc,← mul_sum]
    exact dvd_mul_of_dvd_right (hd.trans (tangent hg (hf t ht))) _
  have hv : D ∣ ∑ i, a i * v i := (dvd_sub_left hu).mp hh.symm.dvd
  simp only [add_sub_cancel_left, mul_left_comm _ g,← mul_sum]
  exact mul_dvd_mul_left g hv

/-- 允许每格使用各自的曲面族、方向系数证书及除数。整个网格共用一个起点。 -/
theorem grid {Z : Type*} {S : Finset Z} {M a : ι → ℤ} (c : ℤ)
    {x v : Z → ι → ℤ} {g D : Z → ℕ}
    (hg : ∀ z ∈ S, 0 < g z) (hd : ∀ z ∈ S, D z ∣ g z)
    (hx : ∀ z ∈ S, ∀ i, M i = x z i + (g z : ℤ) * v z i)
    {s : Z → Finset τ} {f : Z → τ → MvPolynomial ι ℤ} (b : Z → τ → ℤ)
    (hf : ∀ z ∈ S, ∀ t ∈ s z, eval M (f z t) = eval (x z) (f z t))
    (ha : ∀ z ∈ S, ∀ i, a i ≡ ∑ t ∈ s z, b z t * eval (x z) (pderiv i (f z t))
      [ZMOD (D z : ℤ)]) :
    S.lcm (fun z ↦ (g z * D z).gcd (c + ∑ i, a i * x z i).natAbs) ∣
      (c + ∑ i, a i * M i).natAbs := by
  apply Finset.lcm_dvd
  intro z hz
  have hh := direction (x := x z) (v := v z) (a := a) (f := f z) (s := s z)
    (by exact_mod_cast (hg z hz).ne' : (g z : ℤ) ≠ 0)
    (Int.natCast_dvd_natCast.mpr (hd z hz)) (b z)
    (by rw [← funext (hx z hz)]; exact hf z hz) (ha z hz)
  simp_rw [← hx z hz,mul_sub,sum_sub_distrib] at hh
  apply Int.natCast_dvd.mp
  apply (dvd_sub_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))).mp
  rw [add_sub_add_left_eq_sub]
  exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (by rw [Nat.cast_mul]; exact hh)

end Erdos677.Gradient
