module

public import LeanSmallProblems.Erdos677.AnchorStrip

/-!
# 辅助曲线与乘积曲线的共点限制

不同格点按行给出。额外点只要求行坐标不属于指定行。
一般版本允许非乘积曲线和任意底域。
-/

@[expose] public section
namespace Erdos677.AnchorCurve
open Polynomial Finset AnchorDivision AnchorProfile AnchorStrip
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {F G : K[X][Y]} {S : Finset K}
  {T : K → Finset K} {u v : K}

theorem ceiling (hf : F.Monic) (hF : bound F.natDegree F)
    (hG : bound S.card G) (hn : ¬F ∣ G) (ha : vanishes F S T) (hb : vanishes G S T)
    (hu : u ∉ S) (hx : F.evalEval u v = 0) (hy : G.evalEval u v = 0) :
    (∑ x ∈ S, (T x).card) + (F.natDegree - 1) ≤ S.card * F.natDegree := by
  have hr : G %ₘ F ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hf).mp hn
  have hs : vanishes (G %ₘ F) S T := fun x h y g ↦ common (ha x h y g) (hb x h y g)
  exact gap (per_row hf ha) (remainder hf hF hG) hr hs
    (natDegree_lt_natDegree hr (degree_modByMonic_lt _ hf)) hu (common hx hy)

theorem forced (hf : F.Monic) (hF : bound F.natDegree F)
    (hG : bound S.card G) (ha : vanishes F S T) (hb : vanishes G S T)
    (hu : u ∉ S) (hx : F.evalEval u v = 0) (hy : G.evalEval u v = 0)
    (hc : S.card * F.natDegree < (∑ x ∈ S, (T x).card) + (F.natDegree - 1)) :
    F ∣ G := by
  by_contra hn
  exact hc.not_ge (ceiling hf hF hG hn ha hb hu hx hy)

theorem proper (hi : Irreducible G) (hd : 0 < F.natDegree) (hl : F.natDegree < G.natDegree) :
    ¬F ∣ G := by
  rintro ⟨Q,hq⟩
  rcases hi.isUnit_or_isUnit hq with h|h
  · exact hd.ne' (natDegree_eq_zero_of_isUnit h)
  · have hne : F ≠ 0 := by rintro rfl; simp at hd
    rw [hq, natDegree_mul hne h.ne_zero, natDegree_eq_zero_of_isUnit h] at hl
    omega

/-- 两侧的根集可以不同，比例可以任意。 -/
noncomputable def curve (S V : Finset K) (c : K) : K[X][Y] :=
  (base V).map C - C (Polynomial.C c * base S)

theorem read (S V : Finset K) (c x y : K) :
    (curve S V c).evalEval x y = (base V).eval y - c * (base S).eval x := by
  rw [curve, evalEval_sub, evalEval_map_C, evalEval_C, eval_mul, eval_C]

theorem size {V : Finset K} (h : V.card = S.card) (c : K) :
    bound S.card (curve S V c) := by
  apply AnchorDivision.bound.sub
  · intro j
    rw [coeff_map]
    intro hj
    rw [natDegree_C, Nat.add_zero]
    have := le_natDegree_of_ne_zero (C_ne_zero.mp hj)
    rwa [AnchorStrip.degree,h] at this
  · intro j
    by_cases hj : j = 0
    · subst j
      rw [coeff_C_zero, zero_add]
      intro _
      exact natDegree_mul_le.trans (by rw [natDegree_C, AnchorStrip.degree, zero_add])
    · simp [coeff_C, hj]

theorem degree_column {V : Finset K} (h : 0 < V.card) (c : K) :
    (curve S V c).natDegree = V.card := by
  have he : ((base V).map (Polynomial.C : K →+* K[X])).natDegree = V.card :=
    (natDegree_map _).trans (AnchorStrip.degree V)
  rw [curve, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, he]; exact h), he]

theorem grid_limit {V : Finset K} {c : K} (hs : V.card = S.card)
    (hi : Irreducible (curve S V c)) (he : (base V).eval v = c * (base S).eval u)
    (hf : F.Monic) (hF : bound F.natDegree F)
    (hd : 0 < F.natDegree) (hl : F.natDegree < S.card)
    (ht : ∀ x ∈ S, T x ⊆ V) (ha : vanishes F S T) (hu : u ∉ S) (hx : F.evalEval u v = 0) :
    (∑ x ∈ S, (T x).card) + (F.natDegree - 1) ≤ S.card * F.natDegree := by
  have hn := proper hi hd (by rw [degree_column (by omega : 0 < V.card),hs]; exact hl)
  refine ceiling hf hF (size hs c) hn ha ?_ hu hx ?_
  · intro x hx' y hy'
    rw [read, at_root (ht x hx' hy'), at_root hx', mul_zero, sub_zero]
  · rw [read, he, sub_self]

end Erdos677.AnchorCurve
