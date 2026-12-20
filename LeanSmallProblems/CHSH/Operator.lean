module

public import LeanSmallProblems.CHSH.Quantum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Necessity for arbitrary symmetric contractions
We work over the reals (including realifications of complex spaces).
All operators act on one space and different parties commute.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] := H →ₗ[ℝ] H

structure Observable (A : Op H) : Prop where
  symm : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫
  bound : ∀ v, ⟪A v, A v⟫ ≤ ⟪v, v⟫

def gap (A : Op H) (w : H) := ⟪w, w⟫ - ⟪A w, A w⟫

variable {A B C D : Op H}

lemma gap_convex (ha : Observable A) (hb : Observable B) (hab : Function.Commute A B)
    (w : H) : 2 * gap A (B w) ≤ gap A w + gap A (B (B w)) := by
  have h := ha.bound (w - B (B w))
  rw [map_sub, hab (B w), hab w] at h
  simp only [inner_sub_left, inner_sub_right, ← hb.symm w (B w),
    ← hb.symm (A w) (B (A w)), hb.symm (B w) w, hb.symm (B (A w)) (A w)] at h
  unfold gap
  rw [hab (B w), hab w]
  linarith

/-- A commuting contraction decreases the positive quadratic form I-A².
The successive gaps form a bounded convex sequence, so cannot increase. -/
lemma gap_le (ha : Observable A) (hb : Observable B) (hab : Function.Commute A B)
    (w : H) : gap A (B w) ≤ gap A w := by
  by_contra! h
  let d := gap A (B w) - gap A w
  have hd : 0 < d := sub_pos.mpr h
  have aux (n : ℕ) : ∃ z : H, ⟪z, z⟫ ≤ ⟪w, w⟫ ∧ (n : ℝ) * d ≤ gap A z ∧
      gap A z + d ≤ gap A (B z) := by
    induction n with
    | zero =>
      refine ⟨w, le_rfl, ?_, ?_⟩
      · simpa using (show 0 ≤ gap A w from sub_nonneg.mpr (ha.bound w))
      · unfold d
        linarith
    | succ n ih =>
      obtain ⟨z, hz, h₁, h₂⟩ := ih
      refine ⟨B z, (hb.bound z).trans hz, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith
      · linarith [gap_convex ha hb hab z]
  obtain ⟨n, hn⟩ := exists_nat_gt (⟪w, w⟫ / d)
  obtain ⟨z, hz, h₁, _⟩ := aux n
  have hg : gap A z ≤ ⟪z, z⟫ := sub_le_self _ real_inner_self_nonneg
  linarith [(div_lt_iff₀ hd).mp hn]

lemma gap_cross (ha : Observable A) (hb : Observable B) (hc : Observable C)
    (hab : Function.Commute A B) (hac : Function.Commute A C) (w : H) :
    |⟪B w, C w⟫ - ⟪B (A w), C (A w)⟫| ≤ gap A w := by
  have h₁ := ha.bound (B w - C w)
  have h₂ := ha.bound (B w + C w)
  simp only [map_sub, map_add, hab w, hac w, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_comm (B w) (C w),
    real_inner_comm (B (A w)) (C (A w))] at h₁ h₂
  have h₃ := gap_le ha hb hab w
  have h₄ := gap_le ha hc hac w
  unfold gap at *
  rw [hab w] at h₃
  rw [hac w] at h₄
  rw [abs_le]
  constructor <;> linarith

def plus (A D : Op H) (w : H) := (2 : ℝ)⁻¹ • (A w + D w)
def minus (A D : Op H) (w : H) := (2 : ℝ)⁻¹ • (A w - D w)
def angle (A D : Op H) (w : H) := (1 + ⟪A w, D w⟫) / 2
def slack (A D : Op H) (w : H) := (gap A w + gap D w) / 4

lemma axes (A D : Op H) {w : H} (hw : ⟪w, w⟫ = 1) :
    ⟪plus A D w, plus A D w⟫ + slack A D w = angle A D w ∧
    ⟪minus A D w, minus A D w⟫ + slack A D w = 1 - angle A D w := by
  simp only [plus, minus, angle, slack, gap, hw, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm (A w) (D w)]
  constructor <;> ring


lemma axis_cross (ha : Observable A) (hd : Observable D) (hb : Observable B) (hc : Observable C)
    (hab : Function.Commute A B) (hac : Function.Commute A C)
    (hdb : Function.Commute D B) (hdc : Function.Commute D C)
    (hbc : Function.Commute B C) (w : H) :
    |⟪B (plus A D w), C (minus A D w)⟫| ≤ slack A D w := by
  have e : ⟪B (D w), C (A w)⟫ = ⟪B (A w), C (D w)⟫ := by
    rw [hb.symm, hbc (A w), ← hc.symm, real_inner_comm]
  have h₁ := abs_le.mp (gap_cross ha hb hc hab hac w)
  have h₂ := abs_le.mp (gap_cross hd hb hc hdb hdc w)
  simp only [plus, minus, slack, map_smul, map_add, map_sub, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_sub_right, e]
  rw [abs_le]
  constructor <;> linarith

lemma ellipse {x y w : H} {p d : ℝ} (hw : ⟪w, w⟫ = 1)
    (hx : ⟪x, x⟫ + d ≤ p) (hy : ⟪y, y⟫ + d ≤ 1 - p) (hz : |⟪x, y⟫| ≤ d) :
    Cross ⟪w, x⟫ ⟪w, y⟫ p := by
  have h (a b : ℝ) : (a * ⟪w, x⟫ + b * ⟪w, y⟫) ^ 2 ≤
      a ^ 2 * p + b ^ 2 * (1 - p) := by
    have h₁ := real_inner_mul_inner_self_le w (a • x + b • y)
    simp only [hw, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm x y] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
    have h₃ := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
    have h₄ := mul_nonneg (sq_nonneg (a + b)) (sub_nonneg.mpr (abs_le.mp hz).2)
    have h₅ := mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr (abs_le.mp hz).1)
    linarith only [h₁, h₂, h₃, h₄, h₅]
  have hx' : 0 ≤ p := by linarith [h 1 0, sq_nonneg ⟪w, x⟫]
  have hy' : 0 ≤ 1 - p := by linarith [h 0 1, sq_nonneg ⟪w, y⟫]
  refine ⟨by simpa using h 1 0, by simpa using h 0 1, ?_⟩
  by_contra! hn
  have ht := mul_pos (lt_of_le_of_lt (mul_nonneg hx' hy') hn) (sub_pos.mpr hn)
  linarith only [ht, h ((1 - p) * ⟪w, x⟫) (p * ⟪w, y⟫)]

variable {I J K : Type*}

/-- Measurement labels need not be finite or the same for each receiver.
L and R map the two families of settings to their owners. -/
structure Model (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : J → I) (R : K → I) where
  w : H
  unit : ⟪w, w⟫ = 1
  A : Op H
  D : Op H
  B : J → Op H
  C : K → Op H
  ha : Observable A
  hd : Observable D
  hb : ∀ j, Observable (B j)
  hc : ∀ k, Observable (C k)
  ab : ∀ j, Function.Commute A (B j)
  ac : ∀ k, Function.Commute A (C k)
  db : ∀ j, Function.Commute D (B j)
  dc : ∀ k, Function.Commute D (C k)
  bb : ∀ i j, L i ≠ L j → Function.Commute (B i) (B j)
  cc : ∀ i j, R i ≠ R j → Function.Commute (C i) (C j)
  bc : ∀ i j, L i ≠ R j → Function.Commute (B i) (C j)

variable {L : J → I} {R : K → I} {u : J → ℝ} {v : K → ℝ}

def Hits (m : Model H L R) (u : J → ℝ) (v : K → ℝ) :=
  (∀ i, ⟪m.w, m.B i (plus m.A m.D m.w)⟫ = u i) ∧
  (∀ j, ⟪m.w, m.C j (minus m.A m.D m.w)⟫ = v j)

structure Allowed (L : J → I) (R : K → I) (u : J → ℝ) (v : K → ℝ) (p : ℝ) : Prop where
  range : p ∈ Icc (0 : ℝ) 1
  left : ∀ i, u i ^ 2 ≤ p
  right : ∀ j, v j ^ 2 ≤ 1 - p
  cross : ∀ i j, L i ≠ R j → Cross (u i) (v j) p

theorem necessary {m : Model H L R} (hm : Hits m u v) :
    Allowed L R u v (angle m.A m.D m.w) := by
  obtain ⟨h₁, h₂⟩ := axes m.A m.D m.unit
  have hs : 0 ≤ slack m.A m.D m.w := div_nonneg
    (add_nonneg (sub_nonneg.mpr (m.ha.bound _)) (sub_nonneg.mpr (m.hd.bound _))) (by norm_num)
  have h₃ : 0 ≤ ⟪plus m.A m.D m.w, plus m.A m.D m.w⟫ := real_inner_self_nonneg
  have h₄ : 0 ≤ ⟪minus m.A m.D m.w, minus m.A m.D m.w⟫ := real_inner_self_nonneg
  have h (T : Op H) (ht : Observable T) (x : H) : ⟪m.w, T x⟫ ^ 2 ≤ ⟪x, x⟫ := by
    have hcs := real_inner_mul_inner_self_le m.w (T x)
    rw [m.unit, one_mul, ← sq] at hcs
    exact hcs.trans (ht.bound _)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro i
    rw [← hm.1 i]
    exact (h _ (m.hb i) _).trans (by linarith)
  · intro j
    rw [← hm.2 j]
    exact (h _ (m.hc j) _).trans (by linarith)
  · intro i j hn
    rw [← hm.1 i, ← hm.2 j]
    apply ellipse m.unit _ _ (axis_cross m.ha m.hd (m.hb i) (m.hc j)
      (m.ab i) (m.ac j) (m.db i) (m.dc j) (m.bc i j hn) m.w)
    · exact (add_le_add_left ((m.hb i).bound _) _).trans h₁.le
    · exact (add_le_add_left ((m.hc j).bound _) _).trans h₂.le

end CHSH.Quantum
