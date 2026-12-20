module

public import LeanSmallProblems.CHSH.SpinAxes

/-!
# Classification of universal one-receiver compression

The full family may contain infinitely many labels. Two copies of it, one
per receiver, suffice as a universal test. All implementations below are
actual commuting strategies, not additional geometric hypotheses.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Module
namespace CHSH.Quantum.Tilt

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : J → E}

def spanAxes (n : J → E) := Submodule.span ℝ (range n)

omit [FiniteDimensional ℝ E] in
lemma mem (n : J → E) (j : J) : n j ∈ spanAxes n :=
  Submodule.subset_span (mem_range_self j)

lemma extra (large : 3 < finrank ℝ (spanAxes n)) (a b c : E) :
    ∃ (i : J) (x : E), ⟪x, a⟫ = 0 ∧ ⟪x, b⟫ = 0 ∧ ⟪x, c⟫ = 0 ∧ ⟪x, n i⟫ = 1 := by
  classical
  let S : Set E := {a, b, c}
  let V := Submodule.span ℝ S
  have bound : finrank ℝ V ≤ 3 := by
    apply (finrank_span_le_card S).trans
    simp only [S, Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have outside : ∃ i, n i ∉ V := by
    by_contra! h
    have le : spanAxes n ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact h i)
    exact large.not_ge ((Submodule.finrank_mono le).trans bound)
  obtain ⟨i, hi⟩ := outside
  let y := n i - V.starProjection (n i)
  have hy : y ≠ 0 := fun e =>
    hi (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp e).symm)
  have o (w : E) (hw : w ∈ V) : ⟪y, w⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ hw
  have eq : ⟪y, n i⟫ = ⟪y, y⟫ := by
    conv => rhs; rhs; unfold y
    rw [inner_sub_right, o (V.starProjection (n i)) (V.orthogonalProjectionOnto (n i)).property,
      sub_zero]
  refine ⟨i, ⟪y, y⟫⁻¹ • y, ?_⟩
  simp only [real_inner_smul_left, eq, inv_mul_cancel₀ (real_inner_self_pos.mpr hy).ne',
    o a (Submodule.subset_span (by simp [S])), o b (Submodule.subset_span (by simp [S])),
    o c (Submodule.subset_span (by simp [S])), mul_zero, and_self]

lemma extract (large : 3 < finrank ℝ (spanAxes n)) :
    ∃ i j k l, Free (n i) (n j) (n k) (n l) := by
  obtain ⟨i, x, _, _, _, xi⟩ := extra large 0 0 0
  obtain ⟨j, y, yi, _, _, yj⟩ := extra large (n i) 0 0
  obtain ⟨k, z, zi, zj, _, zk⟩ := extra large (n i) (n j) 0
  obtain ⟨l, w, wi, wj, wk, wl⟩ := extra large (n i) (n j) (n k)
  refine ⟨i, j, k, l, fun a b c d => ?_⟩
  let u := a • x + (b - ⟪a • x, n j⟫) • y
  let v := u + (c - ⟪u, n k⟫) • z
  refine ⟨v + (d - ⟪v, n l⟫) • w, ?_⟩
  simp [inner_add_left, real_inner_smul_left, v, u, xi, yi, yj, zi, zj, zk, wi, wj, wk, wl]

omit [FiniteDimensional ℝ E] in
theorem restrict (h : Spin.Doubled n) {i j k l : J} (ij : j ≠ i) (kl : l ≠ k) :
    Pass (n i) (n j) (n k) (n l) := by
  classical
  intro t ht
  obtain ⟨H, g, sp, s, rfl⟩ := ht
  let f := fun a : Bool × J => (a.1, if a.1 then decide (a.2 = i) else decide (a.2 = k))
  let r : Spin.Strategy E H (Prod.fst : Bool × J → Bool) :=
    ⟨s.A, fun a => s.B (f a), s.w, s.unit, s.ha, fun a => s.hb (f a),
      fun a => s.ab (f a), fun a b => s.bc (f a) (f b)⟩
  obtain ⟨K, g', sp', fd, m, ⟨owner, sm⟩, he⟩ :=
    h (r.table (fun a => n a.2)) ⟨H, g, sp, r, rfl⟩
  let d := fun a : Spin.Label => (a.1, four i j k l a)
  let u : Spin.Strategy E K (Prod.fst : Spin.Label → Bool) :=
    ⟨m.A, fun a => m.B (d a), m.w, m.unit, m.ha, fun a => m.hb (d a),
      fun a => m.ab (d a), fun a b => m.bc (d a) (d b)⟩
  refine ⟨K, g', sp', fd, u, ⟨owner, fun a => sm (d a)⟩, funext fun a => ?_⟩
  have e := congrFun he (d a)
  have nd : n (d a).2 = four (n i) (n j) (n k) (n l) a := by
    simp only [d, four, apply_ite n]
  have inv : f (d a) = a := by
    refine Prod.ext rfl ?_
    simp only [f, d, four]
    split_ifs <;> simp [*]
  change ⟪m.A (n (d a).2) m.w, m.B (d a) m.w⟫ =
    ⟪s.A (n (d a).2) s.w, s.B (f (d a)) s.w⟫ at e
  rw [inv, nd] at e
  exact e


/-- Two complete copies of the family detect exactly the same obstruction
as arbitrary labels and receiver types. -/
theorem classification (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Spin.Doubled n ↔ finrank ℝ (spanAxes n) ≤ 3 ∧ Spin.Covered n := by
  refine ⟨fun h => ⟨?_, Spin.force_cap unit h⟩, fun ⟨dim, cap⟩ =>
    (Spin.doubled_iff _ (mem n) dim unit).mpr cap⟩
  by_contra! large
  obtain ⟨i, j, k, l, free⟩ := extract large
  obtain ⟨x, xi, xj, xk, xl⟩ := free 1 0 1 0
  have ij : j ≠ i := by intro e; rw [e, xi] at xj; norm_num at xj
  have kl : l ≠ k := by intro e; rw [e, xk] at xl; norm_num at xl
  let _ : Nonempty J := ⟨i⟩
  obtain ⟨z, hz, fit⟩ := (Spin.force_cap unit h).normalize
  exact four_gap free (unit i) (unit j) (unit k) (unit l) hz
    (by unfold Contact.energy; linarith only [fit i, fit j, fit k, fit l]) (restrict h ij kl)

universe u

theorem any_assignment {I L : Type*} (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (h : Spin.Doubled n) (f : L → J) (o : L → I) (t : L → ℝ)
    (feas : Spin.Feasible.{u} o (n ∘ f) t) : Spin.Single o (n ∘ f) t :=
  Spin.universal _ (mem n) ((classification unit).mp h).1 unit h f o t feas

/-- The negative direction returns an actual strategy on the doubled family. -/
theorem witness (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (bad : ¬ (finrank ℝ (spanAxes n) ≤ 3 ∧ Spin.Covered n)) :
    ∃ t, Spin.Feasible.{0} Prod.fst (fun p : Bool × J => n p.2) t ∧
      ¬ Spin.Single Prod.fst (fun p : Bool × J => n p.2) t := by
  have h := mt (classification unit).mp bad
  unfold Spin.Doubled at h
  push Not at h
  exact h

end CHSH.Quantum.Tilt
