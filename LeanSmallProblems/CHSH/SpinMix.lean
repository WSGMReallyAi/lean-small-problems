module

public import LeanSmallProblems.CHSH.SpinModel

/-! # Mixtures of two physical strategies and the best uniform scalar guarantee -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum.Spin
universe u

variable {E H K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

abbrev SumSpace (H K : Type*) := WithLp 2 (H × K)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] in
lemma extSum {x y : SumSpace H K} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (H × K)).injective (Prod.ext h k)

def blocks (T : Op H) (S : Op K) : Op (SumSpace H K) where
  toFun x := WithLp.toLp 2 (T x.fst, S x.snd)
  map_add' := by intros; apply extSum <;> simp
  map_smul' := by intros; apply extSum <;> simp

def combine (T : E →ₗ[ℝ] Op H) (S : E →ₗ[ℝ] Op K) : E →ₗ[ℝ] Op (SumSpace H K) where
  toFun x := blocks (T x) (S x)
  map_add' := by
    intros
    apply LinearMap.ext
    intro v
    apply extSum <;> simp [blocks]
  map_smul' := by
    intros
    apply LinearMap.ext
    intro v
    apply extSum <;> simp [blocks]

variable {J I : Type*} {o : J → I}

def mix (s : Strategy E H o) (t : Strategy E K o) : Strategy E (SumSpace H K) o where
  A := combine s.A t.A
  B := fun j => blocks (s.B j) (t.B j)
  w := (√2)⁻¹ • WithLp.toLp 2 (s.w, t.w)
  unit := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (by norm_num), WithLp.prod_inner_apply]
    simp only [s.unit, t.unit]
    norm_num
  ha := ⟨fun n x y => congrArg₂ (· + ·) (s.ha.sym n x.fst y.fst) (t.ha.sym n x.snd y.snd),
    fun n m x => extSum (s.ha.anti n m x.fst) (t.ha.anti n m x.snd)⟩
  hb := fun j => ⟨fun x y => congrArg₂ (· + ·) ((s.hb j).symm x.fst y.fst)
      ((t.hb j).symm x.snd y.snd),
    fun x => add_le_add ((s.hb j).bound x.fst) ((t.hb j).bound x.snd)⟩
  ab := fun j n x => extSum (s.ab j n x.fst) (t.ab j n x.snd)
  bc := fun i j h x => extSum (s.bc i j h x.fst) (t.bc i j h x.snd)

lemma midpoint {n : J → E} {v w : J → ℝ} (a : Feasible.{u} o n v) (b : Feasible.{u} o n w) :
    Feasible.{u} o n (fun j => (v j + w j) / 2) := by
  obtain ⟨H, g, sp, s, rfl⟩ := a
  obtain ⟨K, g', sp', t, rfl⟩ := b
  refine ⟨SumSpace H K, inferInstance, inferInstance, mix s t, funext fun j => ?_⟩
  simp only [Strategy.table, mix, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [WithLp.prod_inner_apply]
  change (2:ℝ)⁻¹ * (s.table n j + t.table n j) = (s.table n j + t.table n j) / 2
  ring

variable [FiniteDimensional ℝ E]

/-- The optimum exists even if the direction family is uncountable. -/
lemma best (n : J → E) :
    ∃ (x : E) (p : ℝ), ‖x‖ ≤ 1 ∧ 0 ≤ p ∧ p ≤ 1 ∧ (∀ i, p ≤ |⟪n i, x⟫|) ∧
      ∀ (y : E) (q : ℝ), ‖y‖ ≤ 1 → 0 ≤ q → q ≤ 1 → (∀ i, q ≤ |⟪n i, y⟫|) → q ≤ p := by
  let S := {v : E × ℝ | ∀ i, v.2 ≤ |⟪n i, v.1⟫|}
  have hs : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le continuous_snd (continuous_const.inner continuous_fst).abs
  have c := ((isCompact_closedBall (0 : E) 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).inter_right hs
  obtain ⟨⟨x, p⟩, ⟨⟨hx, hp, hp'⟩, g⟩, h⟩ := c.exists_isMaxOn
    ⟨(0, 0), ⟨by simp, by simp⟩, fun _ => abs_nonneg _⟩ continuous_snd.continuousOn
  refine ⟨x, p, by simpa using hx, hp, hp', g, fun y q hy hq hq' f => ?_⟩
  exact h (a := (y, q)) ⟨⟨by simpa using hy, hq, hq'⟩, f⟩

/-- Scale by 2p². Squaring the improvement leaves a positive square. -/
lemma improve {p : ℝ} (_hp : 0 ≤ p) (lo : p ^ 2 < 1 / 2) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      b ^ 2 = 1 - a ^ 2 + (a * p) ^ 2 ∧ 2 * p < b + a * p := by
  let a := 2 * p ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a < 1 := by unfold a; linarith
  let b := √(1 - a ^ 2 + (a * p) ^ 2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have eq : b ^ 2 = 1 - a ^ 2 + (a * p) ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (a * p)])
  refine ⟨a, b, ha, hu.le, hb, ?_, eq, ?_⟩
  · nlinarith only [eq, hb, mul_nonneg (sq_nonneg a) (show 0 ≤ 1 - p ^ 2 by linarith)]
  have gap : (2 * p - a * p) ^ 2 < b ^ 2 := by
    rw [eq]
    have e := sq_pos_of_pos (sub_pos.mpr hu)
    unfold a at *
    linarith
  nlinarith

end CHSH.Quantum.Spin
