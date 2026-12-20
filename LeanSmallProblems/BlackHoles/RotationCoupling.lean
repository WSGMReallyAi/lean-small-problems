module
public import LeanSmallProblems.BlackHoles.RotationResidual

/-! # Independent dilaton vectors near the uncharged static background

The parameter block contains both spin and electric charges. The scalar fields
and Maxwell fields have unrelated finite index sets. In the weighted variables
all nonlinear terms are at least quadratic. See notes/rotation-coupling.md
for the realization of the diagonal isomorphism and the normalization.
-/
@[expose] public section
noncomputable section
namespace RotationCoupling
open NormedSpace RotationResidual RotationSeries RotationConvergence Filter Topology

variable {Z A ι κ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Fintype ι] [Fintype κ]

abbrev Params (ι : Type*) := ℝ × (ι → ℝ)
abbrev Rows (A ι κ : Type*) := A × (κ → A) × (ι → A) × (ι → A) × A
abbrev Output (A ι κ : Type*) := Params ι × Rows A ι κ

/-- The lap entries include the entire diagonal drift at Schwarzschild.
The constants U and V denote r⁻²/W and r⁻⁴/W. -/
structure Data (Z A ι κ : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedCommRing A] [NormedAlgebra ℝ A] where
  par : Z →L[ℝ] Params ι
  x : Jet Z A
  u : κ → Jet Z A
  c : ι → Jet Z A
  b : ι → Jet Z A
  d : Jet Z A
  a : ι → κ → ℝ
  W : A
  S : A
  y : A
  tau2 : A
  U : A
  V : A

variable (D : Data Z A ι κ)

def diagonal (z : Z) : Output A ι κ :=
  (D.par z, D.x.lap z, fun k => (D.u k).lap z, fun i => (D.c i).lap z,
    fun i => (D.b i).lap z, D.d.lap z)

/-- Perturbation of log electric (sign +1) or magnetic (sign -1) coefficient,
with the indicated jet applied. -/
def logJet (j : Jet Z A → Z →L[ℝ] A) (i : ι) (sign : ℝ) (z : Z) :=
  (∑ k, (sign * D.a i k) • j (D.u k) z) - j D.x z

def charge (i : ι) : Z →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp D.par)
def spin : Z →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp D.par

def elec (i : ι) (z : Z) :=
  charge D i z • (1 : A) + D.W * (D.S * (D.c i).ang z - 2 * D.y * (D.c i).val z)
def magn (i : ι) (z : Z) :=
  D.W * (D.S * (D.b i).ang z - 2 * D.y * (D.b i).val z)
def hTwist (z : Z) := D.d.rad z - 4 * D.W * ∑ i, (D.b i).val z * (D.c i).rad z
def nTwist (z : Z) := 6 * (spin D z • (1 : A)) + D.W *
  (D.S * D.d.ang z - 4 * D.y * D.d.val z - 4 * ∑ i, (D.b i).val z * elec D i z)

def energy (i : ι) (sign : ℝ) (field : Jet Z A) (polar : Z → A) (z : Z) :=
  D.U * exp (D.W * logJet D Jet.val i sign z) *
    (D.S * D.W ^ 2 * D.tau2 * field.rad z ^ 2 + polar z ^ 2)
def el (i : ι) := energy D i 1 (D.c i) (elec D i)
def mag (i : ι) := energy D i (-1) (D.b i) (magn D i)

def xEq (z : Z) :=
  D.x.lap z + 2 * (∑ i, (el D i z + mag D i z)) +
    D.V * exp (-(2 * D.W * D.x.val z)) *
      (D.S ^ 2 * D.W ^ 2 * D.tau2 * hTwist D z ^ 2 + D.S * nTwist D z ^ 2)
def uEq (k : κ) (z : Z) :=
  (D.u k).lap z - 2 * (∑ i, D.a i k • (el D i z - mag D i z))

/-- One formula for the two Maxwell rows. The ratio g / a uses the
opposite sign in the exponential. -/
def maxwell (i : ι) (sign : ℝ) (f g : Jet Z A) (p q : Z → A) (z : Z) :=
  f.lap z + D.W * D.tau2 * logJet D Jet.rad i sign z * f.rad z +
    logJet D Jet.ang i sign z * p z -
    sign • (D.U * exp (D.W * logJet D Jet.val i (-sign) z) *
      (D.S * D.W ^ 2 * D.tau2 * g.rad z * hTwist D z + q z * nTwist D z))

def cEq (i : ι) := maxwell D i 1 (D.c i) (D.b i) (elec D i) (magn D i)
def bEq (i : ι) := maxwell D i (-1) (D.b i) (D.c i) (magn D i) (elec D i)

def dEq (z : Z) :=
  D.d.lap z + 16 * D.tau2 * D.W * (∑ i, (D.b i).val z * (D.c i).rad z) -
    2 * D.W * D.tau2 * D.x.rad z * hTwist D z - 2 * D.x.ang z * nTwist D z -
    4 * ∑ i, (D.W * (D.b i).val z * ((D.c i).lap z + 2 * D.tau2 * (D.c i).rad z) +
      D.W * D.tau2 * (D.b i).rad z * (D.c i).rad z + (D.b i).ang z * elec D i z)

def eqs (z : Z) : Output A ι κ :=
  (D.par z, xEq D z, fun k => uEq D k z, fun i => cEq D i z, fun i => bEq D i z, dEq D z)

@[local fun_prop] private theorem analytic_exp {f : Z → A} {z : Z}
    (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun x => exp (f x)) z :=
  (exp_analytic (𝕂 := ℝ) _).comp hf

attribute [local fun_prop] ContinuousLinearMap.analyticAt

omit [CompleteSpace A] [Fintype ι] in
@[local fun_prop] private theorem log_analytic (j : Jet Z A → Z →L[ℝ] A)
    (i : ι) (s : ℝ) (z : Z) : AnalyticAt ℝ (logJet D j i s) z := by
  unfold logJet
  fun_prop

omit [Fintype ι] in
@[local fun_prop] private theorem el_analytic (i : ι) (z : Z) :
    AnalyticAt ℝ (el D i) z := by unfold el energy elec; fun_prop
omit [Fintype ι] in
@[local fun_prop] private theorem mag_analytic (i : ι) (z : Z) :
    AnalyticAt ℝ (mag D i) z := by unfold mag energy magn; fun_prop

theorem analytic (z : Z) : AnalyticAt ℝ (eqs D) z := by
  unfold eqs
  refine (D.par.analyticAt z).prod (AnalyticAt.prod ?_ ((AnalyticAt.pi ?_).prod
    ((AnalyticAt.pi ?_).prod ((AnalyticAt.pi ?_).prod ?_))))
  · unfold xEq hTwist nTwist elec; fun_prop
  · intro k; unfold uEq; fun_prop
  · intro i; unfold cEq maxwell hTwist nTwist elec magn; fun_prop
  · intro i; unfold bEq maxwell hTwist nTwist elec magn; fun_prop
  · unfold dEq hTwist nTwist elec; fun_prop

omit [CompleteSpace A] in
theorem neutral : eqs D 0 = 0 := by
  simp [eqs, xEq, uEq, cEq, bEq, dEq, maxwell, el, mag, energy, elec, magn,
    logJet, hTwist, nTwist]
  constructor <;> rfl

@[local fun_prop] private theorem ex_diff {f : Z → A} {z : Z}
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (fun x => exp (f x)) z :=
  ((exp_analytic (𝕂 := ℝ) _).differentiableAt).comp z hf

omit [Fintype ι] [CompleteSpace A] in
@[local fun_prop] private theorem log_diff (j : Jet Z A → Z →L[ℝ] A)
    (i : ι) (s : ℝ) (z : Z) : DifferentiableAt ℝ (logJet D j i s) z :=
  (log_analytic D j i s z).differentiableAt

omit [Fintype ι] in
private theorem el_diff (i : ι) (z : Z) : fderiv ℝ (el D i) 0 z = 0 := by
  unfold el energy elec
  simp (disch := fun_prop) [pow_two, fderiv_fun_mul, fderiv_fun_add, fderiv_fun_const]

omit [Fintype ι] in
private theorem mag_diff (i : ι) (z : Z) : fderiv ℝ (mag D i) 0 z = 0 := by
  unfold mag energy magn
  simp (disch := fun_prop) [pow_two, fderiv_fun_mul, fderiv_fun_add, fderiv_fun_const]

private theorem x_diff (z : Z) : fderiv ℝ (xEq D) 0 z = D.x.lap z := by
  have ha (i : ι) := (el_analytic D i 0).differentiableAt
  have hb (i : ι) := (mag_analytic D i 0).differentiableAt
  unfold xEq hTwist nTwist elec
  simp (disch := fun_prop) [pow_two, fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sum,
    fderiv_fun_const, el_diff, mag_diff]

private theorem u_diff (k : κ) (z : Z) : fderiv ℝ (uEq D k) 0 z = (D.u k).lap z := by
  have ha (i : ι) := (el_analytic D i 0).differentiableAt
  have hb (i : ι) := (mag_analytic D i 0).differentiableAt
  unfold uEq
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_sum,
    fderiv_fun_const, fderiv_fun_smul, el_diff, mag_diff]

private theorem maxwell_diff (i : ι) (s : ℝ) (f g : Jet Z A) (p q : Z → A)
    (hp : DifferentiableAt ℝ p 0) (hq : DifferentiableAt ℝ q 0)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (z : Z) :
    fderiv ℝ (maxwell D i s f g p q) 0 z = f.lap z := by
  unfold maxwell hTwist nTwist elec
  have hl : logJet D Jet.ang i s 0 = 0 := by simp [logJet]
  have hr : logJet D Jet.rad i s 0 = 0 := by simp [logJet]
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_const, fderiv_fun_smul, hl, hr, hp0, hq0]

omit [CompleteSpace A] [Fintype κ] in
private theorem d_diff (z : Z) : fderiv ℝ (dEq D) 0 z = D.d.lap z := by
  unfold dEq hTwist nTwist elec
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_const,
    fderiv_fun_sum]

/-- No constraint on the coupling matrix appears in the linearization. -/
theorem linearization (z : Z) : fderiv ℝ (eqs D) 0 z = diagonal D z := by
  have hd : DifferentiableAt ℝ (eqs D) 0 := (analytic D _).differentiableAt
  have hx : DifferentiableAt ℝ (xEq D) 0 := hd.snd.fst
  have hu : DifferentiableAt ℝ (fun z k => uEq D k z) 0 := hd.snd.snd.fst
  have hc : DifferentiableAt ℝ (fun z i => cEq D i z) 0 := hd.snd.snd.snd.fst
  have hb : DifferentiableAt ℝ (fun z i => bEq D i z) 0 := hd.snd.snd.snd.snd.fst
  have ht : DifferentiableAt ℝ (dEq D) 0 := hd.snd.snd.snd.snd.snd
  have he (i : ι) : DifferentiableAt ℝ (elec D i) 0 := by unfold elec; fun_prop
  have hm (i : ι) : DifferentiableAt ℝ (magn D i) 0 := by unfold magn; fun_prop
  have he0 (i : ι) : elec D i 0 = 0 := by simp [elec]
  have hm0 (i : ι) : magn D i 0 = 0 := by simp [magn]
  unfold eqs diagonal
  rw [D.par.differentiableAt.fderiv_prodMk (hx.prodMk (hu.prodMk (hc.prodMk (hb.prodMk ht)))),
    hx.fderiv_prodMk (hu.prodMk (hc.prodMk (hb.prodMk ht))),
    hu.fderiv_prodMk (hc.prodMk (hb.prodMk ht)), hc.fderiv_prodMk (hb.prodMk ht),
    hb.fderiv_prodMk ht, fderiv_pi (differentiableAt_pi.mp hu),
    fderiv_pi (differentiableAt_pi.mp hc), fderiv_pi (differentiableAt_pi.mp hb)]
  simp (disch := first | apply he | apply hm | apply he0 | apply hm0)
    [x_diff, u_diff, cEq, bEq, maxwell_diff, d_diff]

/-- Joint analytic inverse, including uniqueness for nearby profiles. -/
theorem joint [CompleteSpace Z] (T : Z ≃L[ℝ] Output A ι κ)
    (ht : ∀ z, T z = diagonal D z) :
    ∃ G : Output A ι κ → Z, AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, G (eqs D z) = z) ∧ (∀ᶠ y in 𝓝 0, eqs D (G y) = y) := by
  have hD : HasStrictFDerivAt (eqs D) T.toContinuousLinearMap 0 := by
    have hl : fderiv ℝ (eqs D) 0 = T.toContinuousLinearMap := by
      ext z : 1
      exact (linearization D z).trans (ht z).symm
    rw [← hl]
    exact (analytic D 0).hasStrictFDerivAt
  let R := hD.toOpenPartialHomeomorph (eqs D)
  have hx : (0 : Z) ∈ R.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  obtain ⟨p, hp⟩ := analytic D 0
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ Z _).symm T.toContinuousLinearMap :=
    (continuousMultilinearCurryFin1 ℝ Z _).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hD.hasFDerivAt)
  have ha : AnalyticAt ℝ R.symm (eqs D 0) := (R.hasFPowerSeriesAt_symm hx hp (i := T) h1).analyticAt
  have hr := hD.eventually_right_inverse
  have he : R.symm (eqs D 0) = 0 := R.left_inv hx
  rw [neutral] at ha he hr
  exact ⟨R.symm, ha, he, hD.eventually_left_inverse, hr⟩

/-- One positive radius for *all* spin and charge directions in the unit ball.
No uniformity in the coupling matrix or the number of fields is asserted. -/
theorem uniform [CompleteSpace Z] (T : Z ≃L[ℝ] Output A ι κ)
    (ht : ∀ z, T z = diagonal D z) :
    ∃ (P : Series Z) (L r : ℝ),
      HasFPowerSeriesAt (fun z => z - T.symm (eqs D z)) P 0 ∧
      0 < L ∧ 0 < r ∧
      ∀ (p : Params ι), ‖p‖ ≤ 1 → ∀ t : ℝ, |t| < r →
        let x := coeff P (T.symm (p, 0))
        Summable (fun n => ‖t ^ n • x n‖) ∧
        eqs D (value x t) = (t • p, 0) ∧
        ∀ N, ‖value x t - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * (1 / (4 * L)) := by
  have hl : T.toContinuousLinearMap = fderiv ℝ (eqs D) 0 := by
    ext z : 1
    exact (ht z).trans (linearization D z).symm
  obtain ⟨P, hp, hs⟩ := remainder (analytic D 0) (neutral D) T hl
  obtain ⟨d, hd, hsum⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨L, hL, hLd, hP⟩ := geometric hp hd
  let M := T.symm.toContinuousLinearMap
  let r := 1 / (6 * L * (1 + ‖M‖))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨P, L, r, hp, hL, hr, ?_⟩
  intro p hpn t htr x
  have hn : ‖(p, (0 : Rows A ι κ))‖ ≤ 1 := by simpa [Prod.norm_def] using hpn
  have he : r * ‖T.symm (p, 0)‖ ≤ 1 / (6 * L) := by
    calc
      _ ≤ r * (1 + ‖M‖) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact (M.le_of_opNorm_le_of_le le_rfl hn).trans (by simp)
      _ = _ := by unfold r; field_simp
  obtain ⟨ha, hu, _, heq, herr⟩ := all_orders P (T.symm (p, 0)) hL hP hr he htr
  refine ⟨ha, ?_, herr⟩
  have hn' : dist (value x t) 0 < d := by rw [dist_zero_right]; exact hu.trans_lt hLd
  have h' := (hsum hn').tsum_eq
  change value x t = t • T.symm (p, 0) + ∑' k, force P (value x t) k at heq
  rw [h'] at heq
  have hs' : (t • p, (0 : Rows A ι κ)) = t • (p, (0 : Rows A ι κ)) :=
    Prod.ext rfl (smul_zero t).symm
  rw [hs']
  apply T.symm.injective
  rw [map_smul]
  apply add_left_cancel (a := value x t - T.symm (eqs D (value x t)))
  rw [sub_add_cancel, add_comm]
  exact heq

end RotationCoupling
