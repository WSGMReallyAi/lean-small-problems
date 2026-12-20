module

public import LeanSmallProblems.CHSH.SpinCollect

/-! # Every independent quadruple in a cap admits a two-qubit receiver obstruction -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt
open Spin Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v p q : E}

lemma dual_pair (a b l m : ℝ) (h : a * m - b * l ≠ 0) (P Q : ℝ) :
    ∃ x y : ℝ, a/2*x + b/2*y = P ∧ l/2*x + m/2*y = Q := by
  refine ⟨2*(m*P - b*Q)/(a * m - b * l), 2*(a*Q - l*P)/(a * m - b * l), ?_, ?_⟩ <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

lemma Free.rotate (free : Free u v p q) (a b c d l m β : ℝ)
    (h : a * m - b * l ≠ 0) (g : 0 < c ^ 2 + d ^ 2) (hb : 0 < β) :
    Free (col u v a b + β • col p q c d) (col u v a b - β • col p q c d)
      (col u v l m) (β • col p q (-d) c) := by
  intro A B C D
  obtain ⟨r, s, hr, hs⟩ := dual_pair a b l m h ((A+B)/2) C
  obtain ⟨w, z, hw, hz⟩ := dual_pair c d (-d) c (by nlinarith) ((A-B)/2/β) (D/β)
  obtain ⟨x, xu, xv, xp, xq⟩ := free r s w z
  refine ⟨x, ?_⟩
  simp only [col, inner_add_right, inner_sub_right, real_inner_smul_right, xu, xv, xp, xq,
    hr, hs, hw, hz]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  simp; field_simp

lemma strict_pair (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1)
    (x : E) (a : ⟪x, u⟫ = 1) (b : ⟪x, v⟫ = 0) : ⟪u, v⟫ ^ 2 < 1 := by
  have ne : u - ⟪u, v⟫ • v ≠ 0 := by
    intro eq
    have h := congrArg (fun z => ⟪x, z⟫) eq
    simp [inner_sub_right, real_inner_smul_right, a, b] at h
  have g := real_inner_self_pos.mpr ne
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hu, hv, real_inner_comm u v] at g
  linarith

lemma conditions {a b c d : E} (free : Free (a + b) (a - b) c d)
    (he : ⟪a + b, a + b⟫ = 1) (ha : 0 < ⟪a, a + b⟫)
    (bal : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫) :
    0 < 1 - ⟪a - b, a - b⟫ ∧
    2 * (1 + ⟪a + b, a - b⟫) * ⟪c, c⟫ = 1 - ⟪a - b, a - b⟫ := by
  obtain ⟨x, _, _, h, _⟩ := free 0 0 1 0
  have pos := real_inner_self_pos.mpr (show c ≠ 0 by intro e; simp [e] at h)
  have gt := mul_pos ha pos
  have eq := congrArg (fun t => t * ⟪c, c⟫) he
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm a b] at *
  constructor <;> linarith only [gt, he, eq, bal]

variable [FiniteDimensional ℝ E]

theorem four_gap (free : Free u v p q)
    (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hp : ⟪p, p⟫ = 1) (hq : ⟪q, q⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (cover : 1 ≤ energy u v z + energy p q z) :
    ¬ Pass u v p q := by
  intro pass
  obtain ⟨r, ru, rv, rp, rq⟩ := free 1 0 1 0
  obtain ⟨β, e, hb, hb', he, pos, pos', fr, hit⟩ := weights hu hv hp hq
    (strict_pair hu hv r ru rv) (strict_pair hp hq r rp rq) hz cover
  let t := √(energy u v e)
  have pt : 0 < t := Real.sqrt_pos.mpr pos
  have len : ⟪u, e⟫ ^ 2 + ⟪v, e⟫ ^ 2 = 2 * t ^ 2 := by
    rw [show t ^ 2 = _ from Real.sq_sqrt pos.le]
    unfold energy
    ring
  let a := frame u v e
  let b := β • frame p q e
  let c := col u v (-⟪v, e⟫ / t) (⟪u, e⟫ / t)
  let d := β • col p q (-⟪q, e⟫) ⟪p, e⟫
  have hfree : Free (a + b) (a - b) c d := by
    apply free.rotate
    · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      exact div_ne_zero (by nlinarith [sq_pos_of_pos pt]) pt.ne'
    · unfold energy at pos'
      linarith
    exact hb
  have rot := Volume.rotate u v e hu hv pt len
  have hc : c = (-⟪v, e⟫ / (2*t)) • u + (⟪u, e⟫ / (2*t)) • v := by
    unfold c col
    have eq (x : ℝ) : x / t / 2 = x / (2*t) := by field_simp
    rw [eq, eq]
  have eq : a + b = e := hit
  have unit : ⟪a + b, a + b⟫ = 1 := by rw [eq, real_inner_self_eq_norm_sq, he, one_pow]
  have bal : ⟪a, a⟫ + ⟪a, a + b⟫ * ⟪c, c⟫ = ⟪a, a + b⟫ := by
    rw [eq, hc, show ⟪a, e⟫ = t ^ 2 from rot.1]
    exact rot.2.2
  have ha : 0 < ⟪a, a + b⟫ := by
    rw [eq, show ⟪a, e⟫ = t ^ 2 from rot.1]
    positivity
  obtain ⟨gap, hbal⟩ := conditions hfree unit ha bal
  have perp : ⟪a + b, c⟫ = 0 := by rw [eq, real_inner_comm c e, hc]; exact rot.2.1
  have top : ⟪u, e⟫ ^ 2 + ⟪v, e⟫ ^ 2 + β * (⟪p, e⟫ ^ 2 + ⟪q, e⟫ ^ 2) = 2 := by
    have h := congrArg (fun x => ⟪x, e⟫) hit
    change ⟪frame u v e + β • frame p q e, e⟫ = ⟪e, e⟫ at h
    simp only [Contact.frame, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he] at h
    linarith
  have cost : (-⟪v, e⟫ / t)^2 + (⟪u, e⟫ / t)^2 = 2 := by
    rw [div_pow, div_pow, neg_sq, ← add_div, add_comm, len, mul_div_cancel_right₀ _ (by positivity)]
  have axes (j : Label) : ⟪four u v p q j, four u v p q j⟫ = 1 := by
    unfold four
    split_ifs <;> assumption
  obtain ⟨K, g, sp, fd, ⟨s⟩⟩ := hasBell E
  exact impossible s.ha s.w s.unit hfree
    (collect axes pass hb hb' fr s.ha _ _ _ _ _ _ (-⟪q, e⟫) ⟪p, e⟫ top cost)
    unit perp gap hbal

end CHSH.Quantum.Tilt
