module

public import LeanSmallProblems.Erdos677.PeakPower

/-!
# 由幂商分离到任意次数的多项式下界

把需要外部输入的量隔离为每个根的幂商与 1 的距离。
这里不假设任何渐近估计。重根按重数保留。
-/

@[expose] public section
namespace Erdos677.PeakPolynomial
open Polynomial
variable {a b k t s e : ℕ} {y w : ℂ} {δ : ℝ}

private lemma roots_bound (S : Multiset ℂ) (hd : 0 ≤ δ)
    (hr : ∀ z ∈ S, δ ≤ ‖w - z‖) :
    δ ^ S.card ≤ ‖(S.map fun z ↦ w - z).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons x S ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hr x (by simp)) (ih (fun z hz ↦ hr z (by simp [hz])))
      (by positivity) (norm_nonneg _)

theorem product (P : ℂ[X]) (hl : 1 ≤ ‖P.leadingCoeff‖) (hd : 0 ≤ δ)
    (hr : ∀ z ∈ P.roots, δ ≤ ‖w - z‖) : δ ^ P.natDegree ≤ ‖P.eval w‖ := by
  have h := IsAlgClosed.splits P
  rw [h.eval_eq_prod_roots, norm_mul, h.natDegree_eq_card_roots]
  exact (roots_bound P.roots hd hr).trans (le_mul_of_one_le_left (norm_nonneg _) hl)

theorem nearby {x : ℂ} (ha : 0 < a) (hy : (a : ℂ) * y ^ k = b) (hu : 1 ≤ ‖y‖)
    (ht : t * e = k * s) (hd : 2 * δ ≤ 1) (hw : ‖w - y ^ t‖ ≤ δ)
    (hr : 10 ^ e * (2 * δ) ≤ ‖(a : ℂ) ^ s * x ^ e / (b : ℂ) ^ s - 1‖) :
    δ ≤ ‖w - x‖ := by
  by_contra! hh
  have he : ‖x - y ^ t‖ < 2 * δ := by
    have h := norm_add_le (x - w) (w - y ^ t)
    rw [sub_add_sub_cancel, norm_sub_rev x w] at h
    linarith
  exact (not_lt_of_ge (hr.trans (PeakPower.transfer ha hy hu ht (he.le.trans hd))))
    (mul_lt_mul_of_pos_left he (by positivity))

/-- 幂商的下界为显式参数。结论不要求根互异，也允许常数多项式。 -/
theorem lower (P : ℤ[X]) (hp : P ≠ 0) (ha : 0 < a)
    (hy : (a : ℂ) * y ^ k = b) (hu : 1 ≤ ‖y‖) (ht : t * e = k * s)
    (hd : 2 * δ ≤ 1) (hw : ‖w - y ^ t‖ ≤ δ)
    (hr : ∀ x ∈ (P.map (Int.castRingHom ℂ)).roots,
      10 ^ e * (2 * δ) ≤ ‖(a : ℂ) ^ s * x ^ e / (b : ℂ) ^ s - 1‖) :
    δ ^ P.natDegree ≤ ‖(P.map (Int.castRingHom ℂ)).eval w‖ := by
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← natDegree_map_eq_of_injective hi P]
  apply product _ _ ((norm_nonneg _).trans hw) (fun x hx ↦ nearby ha hy hu ht hd hw (hr x hx))
  rw [leadingCoeff_map_of_injective hi, Int.coe_castRingHom, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)

/-- 最高次部分为 uP(w)，低次部分为 v 时的有限不等式。 -/
theorem with_tail {P : ℤ[X]} {u v : ℂ}
    (h : δ ^ P.natDegree ≤ ‖(P.map (Int.castRingHom ℂ)).eval w‖) :
    ‖u‖ * δ ^ P.natDegree - ‖v‖ ≤ ‖u * (P.map (Int.castRingHom ℂ)).eval w + v‖ := by
  have hh := norm_sub_norm_le (u * (P.map (Int.castRingHom ℂ)).eval w) (-v)
  rw [sub_neg_eq_add, norm_neg, norm_mul] at hh
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h (norm_nonneg _)) le_rfl) hh

end Erdos677.PeakPolynomial
