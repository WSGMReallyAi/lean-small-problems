module

public import LeanSmallProblems.CHSH.SectorRotate
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Two arbitrary planar families on three real qubits -/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Plane

variable {E : Type*} {o : E → Bool} {N : E → Ray} {T : E → ℝ}

lemma diagonal {a b c : ℝ} (h : Effect a b c) :
    ∃ (r : Ray) (l m : ℝ), (0 ≤ l ∧ l ≤ 1) ∧ (0 ≤ m ∧ m ≤ 1) ∧
      ∀ z x : ℝ, quad a b c z x =
        l * (z * r.z + x * r.x) ^ 2 + m * (x * r.z - z * r.x) ^ 2 := by
  have aux : ∃ (d : ℝ) (r : Ray), d * (r.z ^ 2 - r.x ^ 2) = a - c ∧
      d * (2 * r.z * r.x) = 2 * b := by
    by_cases hp : 0 < (a - c) ^ 2 + (2 * b) ^ 2
    · obtain ⟨d, r, _, e, f⟩ := polar _ _ hp
      exact ⟨d, r, e, f⟩
    · refine ⟨0, ⟨1, 0, by norm_num⟩, ?_, ?_⟩ <;> rw [zero_mul] <;>
        nlinarith [sq_nonneg (a - c), sq_nonneg (2 * b)]
  obtain ⟨d, r, e, f⟩ := aux
  let l := (a + c + d) / 2
  let m := (a + c - d) / 2
  have eq (z x : ℝ) : quad a b c z x =
      l * (z * r.z + x * r.x) ^ 2 + m * (x * r.z - z * r.x) ^ 2 := by
    unfold quad l m
    linear_combination -(z ^ 2 - x ^ 2) / 2 * e - (z * x) * f -
      (a + c) * (z ^ 2 + x ^ 2) / 2 * r.unit
  have hl := h r.z r.x
  have hm := h (-r.x) r.z
  have k := r.unit
  rw [eq, show r.z * r.z + r.x * r.x = 1 by linarith, mul_comm r.x r.z, sub_self, k] at hl
  rw [eq, show -r.x * r.z + r.z * r.x = 0 by ring,
    show r.z * r.z - -r.x * r.x = 1 by linarith, neg_sq, add_comm (r.x ^ 2), k] at hm
  exact ⟨r, l, m, by simpa using hl, by simpa using hm, eq⟩

namespace Triple

abbrev Space := WithLp 2 (Q × Q)

lemma extS {x y : Space} (e : x.fst = y.fst) (f : x.snd = y.snd) : x = y := by
  apply (WithLp.equiv 2 (Q × Q)).injective
  exact Prod.ext e f

def zOp : Op Space where
  toFun v := WithLp.toLp 2 (v.fst, -v.snd)
  map_add' := by intro x y; apply extS <;> simp [add_comm]
  map_smul' := by intro r x; apply extS <;> simp

def xOp : Op Space where
  toFun v := WithLp.toLp 2 (v.snd, v.fst)
  map_add' := by intro x y; apply extS <;> simp
  map_smul' := by intro r x; apply extS <;> simp

def lift (B : Op Q) : Op Space where
  toFun v := WithLp.toLp 2 (B v.fst, B v.snd)
  map_add' := by intro x y; apply extS <;> simp
  map_smul' := by intro r x; apply extS <;> simp

lemma lift_obs {B : Op Q} (h : Observable B) : Observable (lift B) := by
  constructor
  · intro v w
    exact congrArg₂ (· + ·) (h.symm v.fst w.fst) (h.symm v.snd w.snd)
  · intro v
    exact add_le_add (h.bound v.fst) (h.bound v.snd)

def model (w : Space) (hw : ⟪w, w⟫ = 1) (B : E → Op Q)
    (hb : ∀ i, Observable (B i)) (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j)) :
    Test Space o where
  w := w
  hw := hw
  Z := zOp
  X := xOp
  hz := by
    constructor <;> intros <;> rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] <;> simp [zOp]
  hx := by
    constructor <;> intros <;> rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] <;>
      simp [xOp, add_comm]
  zz := by intro v; apply extS <;> simp [zOp]
  xx := by intro v; apply extS <;> simp [xOp]
  anti := by intro v; apply extS <;> simp [xOp, zOp]
  B i := lift (B i)
  hb i := lift_obs (hb i)
  zb := by intro i v; apply extS <;> simp [lift, zOp]
  xb := by intro i v; apply extS <;> simp [lift, xOp]
  bc := by
    intro i j h v
    exact congrArg (WithLp.toLp 2) (Prod.ext (bc i j h v.fst) (bc i j h v.snd))

def psi (p q : Ray) : Space :=
  WithLp.toLp 2 (ket (p.z * q.z) 0 0 (p.x * q.x), ket 0 (p.x * q.z) (p.z * q.x) 0)

lemma norm (p q : Ray) : ⟪psi p q, psi p q⟫ = 1 := by
  rw [WithLp.prod_inner_apply]
  rw [dot, dot]
  simp [psi]
  linear_combination (q.z ^ 2 + q.x ^ 2) * p.unit + q.unit

def score (p q n : Ray) (B : Op Q) :=
  ⟪dir (zOp (psi p q)) (xOp (psi p q)) n.z n.x, lift B (psi p q)⟫

lemma left (p q n : Ray) (s t : ℝ) :
    score p q n (alice s t) =
      s * (n.z * (p.z ^ 2 - p.x ^ 2)) + t * (n.x * (2 * q.z * q.x)) := by
  simp [score, dir, zOp, xOp, lift, psi, alice, dot]
  linear_combination (2 * t * n.x * q.z * q.x) * p.unit +
    (s * n.z * (p.z ^ 2 - p.x ^ 2)) * q.unit

lemma right (p q n : Ray) (s t : ℝ) :
    score p q n (bob s t) =
      s * (n.z * (q.z ^ 2 - q.x ^ 2)) + t * (n.x * (2 * p.z * p.x)) := by
  simp [score, dir, zOp, xOp, lift, psi, bob, dot]
  linear_combination (s * n.z * (q.z ^ 2 - q.x ^ 2)) * p.unit +
    (2 * t * n.x * p.z * p.x) * q.unit

lemma alice_contraction {s t : ℝ} (h : s ^ 2 + t ^ 2 ≤ 1) : Observable (alice s t) := by
  constructor
  · intro x y
    simp [dot, alice]
    ring
  · intro x
    calc
      _ = (s ^ 2 + t ^ 2) * ⟪x, x⟫ := by rw [dot, dot]; simp [alice]; ring
      _ ≤ _ := mul_le_of_le_one_left real_inner_self_nonneg h


def Side (i : Bool) (B : Op Q) : Prop :=
  if i then ∃ s t, B = bob s t else ∃ s t, B = alice s t

lemma side_comm {i j : Bool} {A B : Op Q} (a : Side i A) (b : Side j B)
    (ne : i ≠ j) : Function.Commute A B := by
  by_cases h : i = true
  · have h' : j = false := Bool.eq_false_iff.mpr (fun e => ne (h.trans e.symm))
    simp only [Side, h, h', ite_true, Bool.false_eq_true, ite_false] at a b
    obtain ⟨s, t, rfl⟩ := a
    obtain ⟨u, v, rfl⟩ := b
    exact (local_comm _ _ _ _).symm
  · have h' : j = true := by
      by_contra k
      exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr k).symm)
    simp only [Side, h, h', ite_true] at a b
    obtain ⟨s, t, rfl⟩ := a
    obtain ⟨u, v, rfl⟩ := b
    exact local_comm _ _ _ _

end Triple

open Triple

def MatrixTest (o : E → Bool) (N : E → Ray) (T : E → ℝ) :=
  ∃ a b c, Effect a b c ∧
    (∀ e, o e = false → T e ^ 2 ≤ quad a b c (N e).z (N e).x) ∧
    (∀ e, o e = true → T e ^ 2 + quad a b c (N e).x (-(N e).z) ≤ 1)

theorem three_qubits (h : MatrixTest o N T) :
    ∃ m : Test Space o, (∀ e, m.value e (N e) = T e) ∧
      ∀ e, ∃ B, Side (o e) B ∧ m.B e = lift B := by
  obtain ⟨a, b, c, he, hl, hr⟩ := h
  obtain ⟨r, l, d, h₁, h₂, id⟩ := diagonal he
  obtain ⟨p, hp, kp⟩ := half (√l) (√(1 - l)) (by
    rw [Real.sq_sqrt h₁.1, Real.sq_sqrt (sub_nonneg.mpr h₁.2)]; ring)
  obtain ⟨q, hq, kq⟩ := half (√(1 - d)) (√d) (by
    rw [Real.sq_sqrt (sub_nonneg.mpr h₂.2), Real.sq_sqrt h₂.1]; ring)
  have aux (e : E) : ∃ B, Observable B ∧ Side (o e) B ∧ score p q (turn r (N e)) B = T e := by
    let n := turn r (N e)
    by_cases k : o e = true
    · have ha : T e ^ 2 ≤ (n.z * √(1 - d)) ^ 2 + (n.x * √(1 - l)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h₂.2),
          Real.sq_sqrt (sub_nonneg.mpr h₁.2)]
        have u := hr e k
        rw [id] at u
        have f := n.unit
        simp only [n, turn, proj, det] at f ⊢
        linarith only [u, f]
      obtain ⟨s, t, hst, hs⟩ := line_response ha
      refine ⟨bob s t, bob_obs hst, ?_, ?_⟩
      · simp only [Side, k, ite_true]
        exact ⟨s, t, rfl⟩
      · rw [right, hq, kp]
        exact hs
    · have ha : T e ^ 2 ≤ (n.z * √l) ^ 2 + (n.x * √d) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h₁.1, Real.sq_sqrt h₂.1]
        have u := hl e (Bool.eq_false_iff.mpr k)
        rw [id] at u
        simp only [n, turn, proj, det]
        linarith only [u]
      obtain ⟨s, t, hst, hs⟩ := line_response ha
      refine ⟨alice s t, alice_contraction hst, ?_, ?_⟩
      · simp only [Side, k]
        exact ⟨s, t, rfl⟩
      · rw [left, hp, kq]
        exact hs
  choose B hb hs hv using aux
  let m : Test Space o := model _ (Triple.norm p q) B hb
    (fun i j => side_comm (hs i) (hs j))
  refine ⟨rotate m (inverse r), fun e => ?_, fun e => ⟨B e, hs e, rfl⟩⟩
  have g := turn_value m (inverse r) (turn r (N e)) e
  rw [inverse_turn] at g
  exact g.trans (hv e)

theorem matrix_iff : Works.{0} o N T univ ↔ MatrixTest o N T := by
  constructor
  · rintro ⟨H, g, sp, hc, m, h⟩
    have k : ∀ i j, Works.{0} o N T {i, j} :=
      fun _ _ => ⟨H, g, sp, hc, m, fun e _ => h e trivial⟩
    exact (pairs_matrix k).2 false true Bool.false_ne_true
  · intro h
    obtain ⟨m, hm, _⟩ := three_qubits h
    exact ⟨Space, inferInstance, inferInstance, inferInstance, m, fun e _ => hm e⟩

end CHSH.Quantum.Plane
