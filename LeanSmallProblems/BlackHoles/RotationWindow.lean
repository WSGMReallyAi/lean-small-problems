module
public import LeanSmallProblems.BlackHoles.RotationFirst
public import LeanSmallProblems.BlackHoles.RotationAngularGap

/-! # Two-sided certificate for a first critical value
The two integrated moments come from scripts/rotation_first.py.
The connection to the geometric quadratic form is in notes/rotation-first.md. -/
@[expose] public section
noncomputable section
namespace RotationWindow
open scoped RealInnerProductSpace
open RotationFirst RotationSchur RotationSpectrum

def cost : ℝ :=
  ((306733084254907602323255141487289574512839285191027592330890137408879924407600) +
    (-85187373014879092118217048360467123375665411985692522597910091056393426111336) *
      Real.sqrt 11) /
    76612765283615934049386251533096195489122225678799343380932598269459140625

def interaction : ℝ :=
  ((-88392062659020145835961438882688301307276880982108073631245628381819262651941932732757864496) +
    (26633504092634237450162598946535202191087487341173966061678270089351996481153357007805144096) *
      Real.sqrt 11) /
    1824825618722813766431685639424029580473725037066918720298140698622465585792911771409375

def upper : ℝ := 627 / 100

theorem root_bounds :
    3.31662479035539 < Real.sqrt 11 ∧ Real.sqrt 11 < 3.3166247903554 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  constructor <;> nlinarith [Real.sqrt_nonneg 11]

theorem sign :
    -0.417 < cost + (upper / 2) ^ 2 * interaction ∧
    cost + (upper / 2) ^ 2 * interaction < -0.416 := by
  unfold cost interaction upper
  constructor <;> linarith only [root_bounds.1, root_bounds.2]

theorem scale : 1.3316 < 1 + Real.sqrt 11 / 10 ∧ 1 + Real.sqrt 11 / 10 < 1.3317 := by
  constructor <;> linarith [root_bounds.1, root_bounds.2]

/-- Algebraic cancellation before either integration.
The four partial derivatives are D times i,j,k,l. -/
theorem clear {V D S : ℝ} (hv : 0 < V) (hd : 0 < D) (hs : 0 < S)
    (U g i j k l p q r t A B : ℝ) :
    V/D*(p/S*((D*i)^2+(D*k)^2)+(D*j)^2+(D*l)^2)
      - 2*(D^2*S*g)*(q*(D*j)+r*(D*i))/D^2
      + 4*(V*D*U)*(D*t)/(V*D) + 2*(V*D*U)^2*(A+B)/(V*D) =
    V*D*(p/S*(i^2+k^2)+j^2+l^2)
      - 2*S*D*g*(q*j+r*i) + 4*U*D*t + 2*U*(V*D*U)*(A+B) := by
  field_simp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The lower inequality needs only strict positivity on nonzero
scalar inputs. The trial at the upper endpoint gives strict negativity. -/
theorem bracket (G : E →L[ℝ] F) (C : E →L[ℝ] E)
    (hc : IsCompactOperator (schur G C)) (hs : (schur G C).IsSymmetric)
    (hlo : ∀ u : E, u ≠ 0 → ∀ v : F, 0 < ⟪u, u⟫ + 3 ^ 2 * trial G C u v)
    {x : E} {y : F} (he : ⟪x, x⟫ = cost) (hb : trial G C x y = interaction / 4) :
    ∃ s, IsLeast (modes G C) s ∧ 3 < s ∧ s < 6.27 := by
  have hn := sign.2
  rw [← he, show interaction = 4 * trial G C x y by linarith, complete] at hn
  have hp : 0 < upper := by norm_num [upper]
  have ha : ⟪x, x⟫ < upper ^ 2 * ⟪schur G C x, x⟫ := by
    linarith only [hn, mul_nonneg (sq_nonneg upper)
      (show 0 ≤ ⟪y + G x, y + G x⟫ from real_inner_self_nonneg)]
  obtain ⟨s, h, hu, _⟩ := first hc hs hp ha
  rw [eliminate]
  refine ⟨s, h, ?_, hu.trans_le (by norm_num [upper])⟩
  obtain ⟨h0, u, hne, hk⟩ := h.1
  have hl := hlo u hne (-(G u))
  rw [complete, neg_add_cancel, inner_zero_left] at hl
  have ht := congrArg (fun v => ⟪v, u⟫) hk
  rw [real_inner_smul_left] at ht
  have hv : 0 < ⟪schur G C u, u⟫ :=
    pos_of_mul_pos_right (ht.symm ▸ (real_inner_self_pos.mpr hne)) (sq_nonneg _)
  by_contra! hle
  linarith [mul_le_mul_of_nonneg_right (show s ^ 2 ≤ 3 ^ 2 by nlinarith) hv.le]

end RotationWindow
