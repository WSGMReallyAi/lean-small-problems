module

public import LeanSmallProblems.CHSH.SpinSpread
public import LeanSmallProblems.CHSH.SpinNarrow

/-! # Combining the angular spread with the three-dimensional width -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Module
namespace CHSH.Quantum.Coherent
open Error Width

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {S L δ : ℝ}

lemma spread_width (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ) (hd : 0 ≤ δ)
    (i j : J) (ij : S ≤ 1 - ⟪n i, n j⟫ ^ 2) (hs : 0 < S) (top : S ≤ 1 / 2) :
    S ^ 3 * width n ^ 4 ≤ 36700160 * δ := by
  have glb := width_glb unit
  have hi : width n ≤ 1 := glb.1 ⟨zero_le_one, width_one unit⟩
  have lo : 0 ≤ width n := glb.2 (fun _ h => h.1)
  rcases lo.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide), mul_zero]
    positivity
  have c : Continuous (fun r : ℝ => S ^ 3 * r ^ 4) := by fun_prop
  apply le_of_tendsto (c.continuousWithinAt (s := Set.Iio (width n)) (x := width n)).tendsto
  filter_upwards [self_mem_nhdsWithin, (Ioi_mem_nhds h : Set.Ioi 0 ∈ 𝓝 (width n))
    |> mem_nhdsWithin_of_mem_nhds] with r hr pos
  change r < width n at hr
  change 0 < r at pos
  exact spread_gap unit tests pos (hr.le.trans hi) hd
    (fun a => hr.not_ge (glb.1 ⟨pos.le, a⟩)) i j ij hs top

lemma width_axis (unit : ∀ i, ⟪n i, n i⟫ = 1) (a : J)
    (low : ∀ i, 1 - L ^ 2 ≤ ⟪n i, n a⟫ ^ 2) (hl : 0 ≤ L) : width n ≤ L := by
  classical
  let V := Submodule.span ℝ ({n a} : Set E)
  have dim : Module.finrank ℝ V ≤ 3 :=
    (finrank_span_le_card ({n a} : Set E)).trans (by simp)
  refine (width_glb unit).1 ⟨hl, V, inferInstance, dim, fun i => ?_⟩
  let x : V := ⟨⟪n i, n a⟫ • n a, V.smul_mem _ (Submodule.mem_span_singleton_self _)⟩
  rw [Submodule.starProjection_minimal]
  apply le_trans (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ x)
  change ‖n i - ⟪n i, n a⟫ • n a‖ ≤ L
  apply le_of_sq_le_sq _ hl
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    unit, unit, real_inner_comm (n i) (n a)]
  linarith only [low i]

/-- L is the supremum of the sines of the angles, with zero included for the empty family. -/
def spread (n : J → E) := √(sSup (insert (0 : ℝ)
  (Set.range (fun x : J × J => 1 - ⟪n x.1, n x.2⟫ ^ 2))))

theorem product (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ) (hd : 0 ≤ δ) :
    0 ≤ width n ∧ width n ≤ spread n ∧ spread n ≤ 1 ∧
    worst.{u,v,l,i,j} n ≤ 8 * distance n * spread n ∧
    spread n ^ 6 * width n ^ 4 ≤ 293601280 * δ := by
  let T := insert (0 : ℝ) (Set.range (fun x : J × J => 1 - ⟪n x.1, n x.2⟫ ^ 2))
  have zero : 0 ∈ T := Set.mem_insert _ _
  have top : 1 ∈ upperBounds T := by
    rintro _ (rfl | ⟨x, rfl⟩)
    · exact zero_le_one
    exact sub_le_self _ (sq_nonneg _)
  have ub := isLUB_csSup (show T.Nonempty from ⟨0, zero⟩) ⟨1, top⟩
  have pos := ub.1 zero
  have hi := ub.2 top
  have eq : spread n ^ 2 = sSup T := Real.sq_sqrt pos
  have hp : 0 ≤ spread n := Real.sqrt_nonneg _
  have lo : 0 ≤ width n := (width_glb unit).2 (fun _ h => h.1)
  have low (i j : J) : 1 - spread n ^ 2 ≤ ⟪n i, n j⟫ ^ 2 := by
    have h : 1 - ⟪n i, n j⟫ ^ 2 ≤ sSup T := ub.1 (Or.inr ⟨(i,j), rfl⟩)
    linarith
  have cases : width n ≤ spread n ∧ worst.{u,v,l,i,j} n ≤ 8 * distance n * spread n := by
    cases isEmpty_or_nonempty J with
    | inr ne =>
      obtain ⟨a⟩ := ne
      exact ⟨width_axis unit a (fun i => low i a) hp,
        narrow unit (Paper.inner_unit.mp (unit a)) (fun i => low i a) hp⟩
    | inl empty =>
      have w : width n ≤ 0 := (width_glb unit).1 ⟨le_rfl, ⊥, inferInstance, by simp,
        fun i => isEmptyElim i⟩
      have d : distance n ≤ 0 := (dist_glb unit).1 ⟨le_rfl, n, fun i => isEmptyElim i,
        Paper.region_iff.mpr ⟨⟨⊥, inferInstance, by simp, fun i => isEmptyElim i⟩,
          0, by simp, fun i => isEmptyElim i⟩, fun i => isEmptyElim i⟩
      have nonneg : 0 ≤ distance n := (dist_glb unit).2 (fun _ h => h.1)
      refine ⟨w.trans hp, ?_⟩
      have aux := (le_min_iff.mp (worst_le_dist.{u,v,l,i,j} unit)).2
      rw [d.antisymm nonneg] at aux ⊢
      linarith
  refine ⟨lo, cases.1, by nlinarith, cases.2, ?_⟩
  rcases pos.eq_or_lt with h | h
  · rw [show spread n = 0 by nlinarith, zero_pow (by decide), zero_mul]
    positivity
  obtain ⟨y, hy, lt⟩ := exists_lt_of_lt_csSup (show T.Nonempty from ⟨0, zero⟩)
    (show sSup T / 2 < sSup T by linarith)
  rcases hy with rfl | ⟨⟨a,b⟩, rfl⟩
  · linarith
  have g := spread_width unit tests hd a b lt.le (by linarith) (by linarith)
  rw [show spread n ^ 6 = (spread n ^ 2) ^ 3 by ring, eq]
  linarith only [g]

end CHSH.Quantum.Coherent
