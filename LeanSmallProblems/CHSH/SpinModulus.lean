module

public import LeanSmallProblems.CHSH.SpinMetrics

/-! # A dimension-independent stability modulus from doubled four-setting tests -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Round Width

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {δ : ℝ}

lemma fourth_loss {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (eq : x ^ 4 = δ) :
    ∃ h, 0 ≤ h ∧ √(6 * δ) ≤ 2 * q * h ∧ loss h ≤ 11 * x := by
  let h := 7 / 4 * x ^ 2
  have hp := qpos
  have hh : 0 ≤ h := by unfold h; positivity
  refine ⟨h, hh, ?_, ?_⟩
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, qsq, ← eq]
    unfold h
    nlinarith [show 0 ≤ x ^ 4 by positivity]
  have cut : τ h ≤ 5 * x ^ 2 := by
    have le : 7 * q ≤ 5 := by nlinarith [qsq]
    unfold τ h
    linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg x)]
  have root : √(2 * τ h) ≤ 4 * x := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  unfold loss
  have hle : h ≤ 7 / 4 * x := by unfold h; nlinarith
  nlinarith

theorem distance_bound (unit : ∀ i, ⟪n i, n i⟫ = 1) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (tests : FourNear n δ) :
    distance n ≤ √2 * (2 * width n + 11 * δ ^ ((4 : ℝ)⁻¹)) := by
  let x := δ ^ ((4 : ℝ)⁻¹)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := Real.rpow_le_one hd hd' (by norm_num)
  have eq : x ^ 4 = δ := Real.rpow_inv_natCast_pow hd (by decide : (4 : ℕ) ≠ 0)
  obtain ⟨h, hh, cover, lim⟩ := fourth_loss hx hx' eq
  have fit := local_floor unit tests hd cover
  have g := dist_glb unit
  have top : distance n ≤ 2 := g.1 ⟨by norm_num, exact_two unit⟩
  rw [← div_le_iff₀' (by positivity : 0 < √2), ← sub_le_iff_le_add,
    ← div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply (width_glb unit).2
  rintro r ⟨hr, V, fd, dim, close⟩
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2), sub_le_iff_le_add,
    div_le_iff₀' (by positivity : 0 < √2)]
  change distance n ≤ √2 * (2 * r + 11 * x)
  by_cases small : r < 1
  · have res := rounding unit hh fit V dim hr small close
    have hl : 0 ≤ loss h := by unfold loss τ; have := qpos; positivity
    apply le_trans (g.1 ⟨by positivity, res⟩)
    gcongr
  apply top.trans
  have : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  exact (show 2 ≤ 2 * r + 11 * x by linarith).trans (le_mul_of_one_le_left (by positivity) this)

lemma sharpen {d w x t : ℝ} (d0 : 0 ≤ d) (d2 : d ≤ 2)
    (hw : w ^ 18 ≤ 2 ^ 39 * δ) (hd : d ≤ √2 * (2 * w + 11 * x))
    (ht : 0 ≤ t) (e : t ^ 18 = δ) (hx : x ^ 4 = δ) : d ≤ 13 * t := by
  by_cases big : 1 / 6 ≤ t
  · linarith
  have wt : w ≤ 9 / 2 * t := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (18 : ℕ) ≠ 0)
    rw [mul_pow, e] at h
    linarith only [hw, h, show 0 ≤ δ from e ▸ by positivity]
  have xt : x ≤ t ^ 4 := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (4 : ℕ) ≠ 0)
    rw [← pow_mul, hx, ← e] at h
    exact h.not_ge (pow_le_pow_of_le_one ht (by linarith) (by decide))
  have le : x ≤ t / 216 := by
    apply xt.trans
    have h := pow_le_pow_left₀ ht (show t ≤ 1 / 6 by linarith) 3
    linarith only [mul_le_mul_of_nonneg_left h ht]
  have s : √2 ≤ 10 / 7 := by rw [Real.sqrt_le_iff]; norm_num
  have pos : 0 ≤ 2 * w + 11 * x :=
    nonneg_of_mul_nonneg_right (d0.trans hd) (by positivity)
  apply hd.trans
  apply le_trans (mul_le_mul_of_nonneg_right s pos)
  linarith

theorem distance_modulus (unit : ∀ i, ⟪n i, n i⟫ = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (tests : FourNear n δ) :
    distance n ≤ 13 * δ ^ ((18 : ℝ)⁻¹) :=
  sharpen ((dist_glb unit).2 (fun _ h => h.1)) ((dist_glb unit).1 ⟨by norm_num, exact_two unit⟩)
    (width_bound unit hd tests) (distance_bound unit hd hd' tests) (by positivity)
    (Real.rpow_inv_natCast_pow hd (by decide : (18 : ℕ) ≠ 0))
    (Real.rpow_inv_natCast_pow hd (by decide : (4 : ℕ) ≠ 0))

theorem modulus (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    worst.{u,v,l,i,j} n ≤ 26 * localError n ^ ((18 : ℝ)⁻¹) := by
  obtain ⟨⟨hd, hd'⟩, best⟩ := local_optimum unit
  linarith only [(le_min_iff.mp (worst_le_dist.{u,v,l,i,j} unit)).2,
    distance_modulus unit hd hd' best.1.2]

/-- The two geometric bounds and their operational consequence at the least local tolerance. -/
theorem stability (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    localError n ≤ worst.{u,u,j,0,j} n ∧
    worst.{u,v,l,i,j} n ≤ min 1 (2 * distance n) ∧
    width n ^ 18 ≤ 2 ^ 39 * localError n ∧
    distance n ≤ √2 * (2 * width n + 11 * localError n ^ ((4 : ℝ)⁻¹)) ∧
    (distance n / 13) ^ 18 ≤ localError n ∧
    worst.{u,v,l,i,j} n ≤ 26 * localError n ^ ((18 : ℝ)⁻¹) := by
  obtain ⟨⟨hd, hd'⟩, best⟩ := local_optimum unit
  refine ⟨local_le_worst unit, worst_le_dist unit, width_bound unit hd best.1.2,
    distance_bound unit hd hd' best.1.2, ?_, modulus unit⟩
  have h := distance_modulus unit hd hd' best.1.2
  have lo : 0 ≤ distance n := (dist_glb unit).2 (fun _ hr => hr.1)
  have le : distance n / 13 ≤ localError n ^ ((18 : ℝ)⁻¹) := by linarith
  exact (pow_le_pow_left₀ (by positivity) le 18).trans_eq
    (Real.rpow_inv_natCast_pow hd (by decide : (18 : ℕ) ≠ 0))

/-- Direct use with no infima and with unrelated label, owner and state universes. -/
theorem from_four (unit : ∀ i, ⟪n i, n i⟫ = 1) {ε : ℝ} (he : 0 ≤ ε)
    (tests : FourNear n ((ε / 26) ^ 18)) : Guarantee.{u,v,l,i} n ε := by
  have le : localError n ≤ (ε / 26) ^ 18 :=
    (local_optimum unit).2.2 ⟨by positivity, tests⟩
  have low := (local_optimum unit).1.1
  have h := Real.rpow_le_rpow low le (by norm_num : (0:ℝ) ≤ (18 : ℝ)⁻¹)
  rw [show ((18:ℝ)⁻¹) = ((18 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
  intro L I f o t ht
  apply ((worst_optimum.{u,v,l,i,j} unit).2.1.2 L I f o t ht).mono
  linarith only [modulus.{u,v,l,i,j} unit, h]

end CHSH.Quantum.Error
