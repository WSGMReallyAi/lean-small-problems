module

public import LeanSmallProblems.CHSH.Operator
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Planar projections for two receivers
A single symmetric form bounds both families, in complementary directions.
The converse by a three-qubit state is given in notes/chsh-plane.md.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Submodule
namespace CHSH.Quantum.Plane

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I J : Type*}

def quad (a b c z x : ℝ) := a * z ^ 2 + 2 * b * z * x + c * x ^ 2

def Effect (a b c : ℝ) := ∀ z x, 0 ≤ quad a b c z x ∧ quad a b c z x ≤ z ^ 2 + x ^ 2

def dir (u v : H) (z x : ℝ) := z • u + x • v

lemma pyth (K : Submodule ℝ H) [K.HasOrthogonalProjection] (y : H) :
    ⟪K.starProjection y, K.starProjection y⟫ +
      ⟪y - K.starProjection y, y - K.starProjection y⟫ = ⟪y, y⟫ := by
  have h := starProjection_inner_eq_zero y _ (K.starProjection_apply_mem y)
  rw [inner_sub_left] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_comm y (K.starProjection y)]
  linarith

lemma bound (u v : H) (hv : ⟪v, v⟫ ≤ 1) : ⟪u, v⟫ ^ 2 ≤ ⟪u, u⟫ := by
  rw [sq]
  exact (real_inner_mul_inner_self_le u v).trans
    (mul_le_of_le_one_right real_inner_self_nonneg hv)

theorem separate_full [CompleteSpace H] (u v : H)
    (iso : ∀ z x, ⟪dir u v z x, dir u v z x⟫ = z ^ 2 + x ^ 2)
    (p : I → H) (q : J → H) (hp : ∀ i, ⟪p i, p i⟫ ≤ 1) (hq : ∀ j, ⟪q j, q j⟫ ≤ 1)
    (orth : ∀ i j, ⟪p i, q j⟫ = 0) :
    ∃ a b c, Effect a b c ∧
      (∀ i z x, ⟪dir u v z x, p i⟫ ^ 2 ≤ quad a b c z x) ∧
      (∀ j z x, ⟪dir u v z x, q j⟫ ^ 2 + quad a b c z x ≤ z ^ 2 + x ^ 2) ∧
      ∃ l r : H, (∀ z x, ⟪dir l r z x, dir l r z x⟫ = quad a b c z x) ∧
        ∀ i z x, ⟪dir l r z x, p i⟫ = ⟪dir u v z x, p i⟫ := by
  let K := (Submodule.span ℝ (Set.range q))ᗮ
  have hpK (i : I) : p i ∈ K := by
    have h : Submodule.span ℝ (Set.range q) ≤ (ℝ ∙ p i)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact mem_orthogonal_singleton_iff_inner_right.mpr (orth i j)
    exact fun y hy => mem_orthogonal_singleton_iff_inner_left.mp (h hy)
  have hqK (j : J) : q j ∈ Kᗮ :=
    (Submodule.span ℝ (Set.range q)).le_orthogonal_orthogonal
      (Submodule.subset_span (Set.mem_range_self j))
  let P := K.starProjection
  refine ⟨⟪P u, P u⟫, ⟪P u, P v⟫, ⟪P v, P v⟫, ?_⟩
  have id (z x : ℝ) :
      quad ⟪P u, P u⟫ ⟪P u, P v⟫ ⟪P v, P v⟫ z x = ⟪P (dir u v z x), P (dir u v z x)⟫ := by
    simp only [dir, quad, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (P u) (P v)]
    ring
  have energy (z x : ℝ) : ⟪P (dir u v z x), P (dir u v z x)⟫ +
      ⟪dir u v z x - P (dir u v z x), dir u v z x - P (dir u v z x)⟫ = z ^ 2 + x ^ 2 :=
    (pyth K _).trans (iso z x)
  refine ⟨?_, ?_, ?_, P u, P v, ?_, ?_⟩
  · intro z x
    rw [id]
    exact ⟨real_inner_self_nonneg, (le_add_of_nonneg_right real_inner_self_nonneg).trans_eq
      (energy z x)⟩
  · intro i z x
    have e := starProjection_inner_eq_zero (dir u v z x) _ (hpK i)
    rw [inner_sub_left, sub_eq_zero] at e
    rw [id, e]
    exact bound _ _ (hp i)
  · intro j z x
    have h := bound (dir u v z x - P (dir u v z x)) (q j) (hq j)
    have he : ⟪P (dir u v z x), q j⟫ = 0 :=
      inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) (hqK j)
    rw [inner_sub_left, he, sub_zero] at h
    rw [id, add_comm]
    exact (add_le_add_right h _).trans_eq (energy z x)
  · intro z x
    rw [id]
    simp only [dir, map_smul, map_add]
  · intro i z x
    have e := starProjection_inner_eq_zero (dir u v z x) _ (hpK i)
    rw [inner_sub_left, sub_eq_zero] at e
    simpa only [dir, P, map_smul, map_add] using e.symm

theorem separate [CompleteSpace H] (u v : H)
    (iso : ∀ z x, ⟪dir u v z x, dir u v z x⟫ = z ^ 2 + x ^ 2)
    (p : I → H) (q : J → H) (hp : ∀ i, ⟪p i, p i⟫ ≤ 1) (hq : ∀ j, ⟪q j, q j⟫ ≤ 1)
    (orth : ∀ i j, ⟪p i, q j⟫ = 0) :
    ∃ a b c, Effect a b c ∧
      (∀ i z x, ⟪dir u v z x, p i⟫ ^ 2 ≤ quad a b c z x) ∧
      (∀ j z x, ⟪dir u v z x, q j⟫ ^ 2 + quad a b c z x ≤ z ^ 2 + x ^ 2) := by
  obtain ⟨a, b, c, h, f, g, _⟩ := separate_full u v iso p q hp hq orth
  exact ⟨a, b, c, h, f, g⟩

/-- Z and X are trusted anticommuting reflections. The other parties
may choose arbitrary symmetric contractions, with arbitrary index sets. -/
theorem necessary_full [CompleteSpace H] (w : H) (hw : ⟪w, w⟫ = 1) (Z X : Op H)
    (hz : Observable Z) (hx : Observable X)
    (zz : ∀ y, Z (Z y) = y) (xx : ∀ y, X (X y) = y)
    (anti : ∀ y, Z (X y) = -X (Z y))
    (B : I → Op H) (C : J → Op H)
    (hb : ∀ i, Observable (B i)) (hc : ∀ j, Observable (C j))
    (zb : ∀ i, Function.Commute Z (B i)) (xb : ∀ i, Function.Commute X (B i))
    (zc : ∀ j, Function.Commute Z (C j)) (xc : ∀ j, Function.Commute X (C j))
    (bc : ∀ i j, Function.Commute (B i) (C j)) :
    ∃ a b c, Effect a b c ∧
      (∀ i z x, ⟪dir (Z w) (X w) z x, B i w⟫ ^ 2 ≤ quad a b c z x) ∧
      (∀ j z x, ⟪dir (Z w) (X w) z x, C j w⟫ ^ 2 + quad a b c x (-z) ≤ z ^ 2 + x ^ 2) ∧
      ∃ l r : H, (∀ z x, ⟪dir l r z x, dir l r z x⟫ = quad a b c z x) ∧
        ∀ i z x, ⟪dir l r z x, B i w⟫ = ⟪dir (Z w) (X w) z x, B i w⟫ := by
  have iz (y t : H) : ⟪Z y, Z t⟫ = ⟪y, t⟫ := by rw [hz.symm, zz]
  have ix (y t : H) : ⟪X y, X t⟫ = ⟪y, t⟫ := by rw [hx.symm, xx]
  have zx : ⟪Z w, X w⟫ = 0 := by
    have h : ⟪Z w, X w⟫ = -⟪X w, Z w⟫ := by
      rw [hz.symm, anti, inner_neg_right, ← hx.symm]
    rw [real_inner_comm (Z w)] at h
    linarith
  have iso (z x : ℝ) : ⟪dir (Z w) (X w) z x, dir (Z w) (X w) z x⟫ = z ^ 2 + x ^ 2 := by
    simp only [dir, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (Z w) (X w), iz, ix, zx, hw]
    ring
  have orth (i : I) (j : J) : ⟪B i w, Z (X (C j w))⟫ = 0 := by
    have e : ⟪B i w, Z (X (C j w))⟫ = -⟪Z (X (C j w)), B i w⟫ := by
      rw [anti, inner_neg_right, (hb i).symm, ← xb i, ← zb i, bc i j, zc j, xc j,
        ← (hc j).symm, ← hx.symm, ← hz.symm, anti (C j w), inner_neg_left]
    rw [real_inner_comm (B i w)] at e
    linarith
  obtain ⟨a, b, c, h, hp, hq, hv⟩ := separate_full (Z w) (X w) iso (fun i => B i w)
    (fun j => Z (X (C j w))) (fun i => ((hb i).bound w).trans_eq hw)
    (fun j => by rw [iz, ix]; exact ((hc j).bound w).trans_eq hw) orth
  refine ⟨a, b, c, h, hp, ?_, hv⟩
  intro j z x
  have e : dir (Z w) (X w) x (-z) = Z (X (dir (Z w) (X w) z x)) := by
    simp only [dir, map_add, map_smul, xx, anti (Z w), zz, neg_smul, smul_neg]
    rw [add_comm]
  have r := hq j x (-z)
  rw [e, iz, ix, neg_sq, add_comm (x ^ 2)] at r
  exact r

theorem necessary [CompleteSpace H] (w : H) (hw : ⟪w, w⟫ = 1) (Z X : Op H)
    (hz : Observable Z) (hx : Observable X)
    (zz : ∀ y, Z (Z y) = y) (xx : ∀ y, X (X y) = y)
    (anti : ∀ y, Z (X y) = -X (Z y))
    (B : I → Op H) (C : J → Op H)
    (hb : ∀ i, Observable (B i)) (hc : ∀ j, Observable (C j))
    (zb : ∀ i, Function.Commute Z (B i)) (xb : ∀ i, Function.Commute X (B i))
    (zc : ∀ j, Function.Commute Z (C j)) (xc : ∀ j, Function.Commute X (C j))
    (bc : ∀ i j, Function.Commute (B i) (C j)) :
    ∃ a b c, Effect a b c ∧
      (∀ i z x, ⟪dir (Z w) (X w) z x, B i w⟫ ^ 2 ≤ quad a b c z x) ∧
      (∀ j z x, ⟪dir (Z w) (X w) z x, C j w⟫ ^ 2 + quad a b c x (-z) ≤ z ^ 2 + x ^ 2) := by
  obtain ⟨a, b, c, h, f, g, _⟩ :=
    necessary_full w hw Z X hz hx zz xx anti B C hb hc zb xb zc xc bc
  exact ⟨a, b, c, h, f, g⟩

/-- Two axes on one side and a 45 degree rotation on the other.
Homogeneity lets us work with unnormalised diagonal directions. -/
theorem four_obstruction (a b c : ℝ) (hz : 3 / 5 ≤ quad a b c 1 0)
    (hx : 3 / 5 ≤ quad a b c 0 1)
    (hp : quad a b c 1 1 ≤ 4 / 5) (hm : quad a b c 1 (-1) ≤ 4 / 5) : False := by
  unfold quad at *
  linarith

end CHSH.Quantum.Plane
