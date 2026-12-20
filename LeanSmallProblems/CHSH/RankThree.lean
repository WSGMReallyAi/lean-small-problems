module

public import LeanSmallProblems.CHSH.RankPlane
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Tactic.Module

/-!
# The six-to-five dimension obstruction for real three-dimensional effects

Two receiver blocks and the slack would each allow a plane of perturbations.
The target of their sum has only five independent coordinates.
See Chiribella, arXiv:2311.10929, Theorem 1 and Corollaries 1–2.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open LinearMap Module
namespace CHSH.Quantum.Rank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def readFive (b : OrthonormalBasis (Fin 3) ℝ E) : EndR E →ₗ[ℝ] E × ℝ × ℝ :=
  (applyₗ (b 0)).prod (((innerₗ E (b 1)).comp (applyₗ (b 1))).prod
    ((innerₗ E (b 2)).comp (applyₗ (b 1))))

omit [FiniteDimensional ℝ E] in
lemma detect (b : OrthonormalBasis (Fin 3) ℝ E) {D : EndR E}
    (hd : D.IsSymmetric) (ht : trace ℝ E D = 0) (h : readFive b D = 0) : D = 0 := by
  have h0 : D (b 0) = 0 := congrArg Prod.fst h
  have h1 : ⟪b 1, D (b 1)⟫ = 0 := congrArg (fun w => w.2.1) h
  have h2 : ⟪b 2, D (b 1)⟫ = 0 := congrArg (fun w => w.2.2) h
  have f (x : E) : ⟪b 0, D x⟫ = 0 := by rw [← hd, h0, inner_zero_left]
  have v1 : D (b 1) = 0 := by
    have e := b.sum_repr' (D (b 1))
    rw [Fin.sum_univ_three, f, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at e
    exact e.symm
  rw [trace_eq_sum_inner D b, Fin.sum_univ_three, f, h1, zero_add, zero_add] at ht
  have v2 : D (b 2) = 0 := by
    have g : ⟪b 1, D (b 2)⟫ = 0 := by rw [← hd, v1, inner_zero_left]
    have e := b.sum_repr' (D (b 2))
    rw [Fin.sum_univ_three, f, g, ht, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at e
    exact e.symm
  ext x
  change D x = 0
  rw [← b.sum_repr' x, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
    h0, v1, v2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

abbrev Two := ℝ × ℝ
abbrev Six := Two × Two × Two

variable {A B S : EndR E}

theorem dependence (dim : finrank ℝ E = 3)
    (p : Plane A) (q : Plane B) (s : Plane S) :
    ∃ x y z : Two, p.dir x + q.dir y + s.dir z = 0 ∧
      (p.dir x ≠ 0 ∨ q.dir y ≠ 0) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  let first : Six →ₗ[ℝ] Two := LinearMap.fst ℝ _ _
  let rest : Six →ₗ[ℝ] Two × Two := LinearMap.snd ℝ _ _
  let tot := p.dir.comp first + q.dir.comp ((LinearMap.fst ℝ _ _).comp rest) +
    s.dir.comp ((LinearMap.snd ℝ _ _).comp rest)
  let test := (readFive b).comp tot
  have ni : ¬ Function.Injective test := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    simp [Six, Two, finrank_prod, dim] at le
  rw [← ker_eq_bot] at ni
  obtain ⟨⟨x, y, z⟩, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ni
  have eq : p.dir x + q.dir y + s.dir z = 0 := by
    apply detect b (((p.sym x).add (q.sym y)).add (s.sym z))
    · simp only [map_add, p.tr, q.tr, s.tr, add_zero]
    · exact hm
  refine ⟨x, y, z, eq, ?_⟩
  by_contra! he
  rw [he.1, he.2, add_zero, zero_add] at eq
  exact hn (Prod.ext (p.faithful he.1) (Prod.ext (q.faithful he.2) (s.faithful eq)))

/-- A strict trace margin forces the slack to admit a two-plane. -/
lemma wide_slack (hs : S.IsPositive) (ht : 1 < trace ℝ E S)
    (hle : ∀ z, ⟪S z, z⟫ ≤ ⟪z, z⟫) : 2 ≤ finrank ℝ (range S) := by
  by_contra! h
  rcases single (show finrank ℝ (range S) ≤ 1 by omega) hs.1 with h0 | ⟨x, hx, he⟩
  · rw [h0, map_zero] at ht
    linarith
  have g := hle x
  conv at g => lhs; arg 2; rw [he]
  rw [LinearMap.smul_apply, outer_apply, hx, one_smul, real_inner_smul_left, hx, mul_one] at g
  linarith

variable {I : Type*} [Fintype I]

def slack (M : I → EndR E) : EndR E := LinearMap.id - ∑ i, M i

def slice (τ : I → ℝ) : Set (I → EndR E) :=
  {M | (∀ i, (M i).IsPositive) ∧ (∀ i, trace ℝ E (M i) = τ i) ∧ (slack M).IsPositive}

variable {τ : I → ℝ} {M : I → EndR E}

lemma slack_rank (dim : finrank ℝ E = 3) (ht : ∑ i, τ i < 2)
    (hm : M ∈ slice τ) : 2 ≤ finrank ℝ (range (slack M)) := by
  apply wide_slack hm.2.2
  · simp only [slack, map_sub, trace_id, dim, Nat.cast_ofNat, map_sum, hm.2.1]
    linarith
  intro z
  rw [slack, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left]
  exact sub_le_self _ ((isPositive_sum _ (fun i _ => hm.1 i)).inner_nonneg_left z)

lemma step_size {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, |s| = t → |s| * a ≤ 1 ∧ |s| * b ≤ 1 ∧ |s| * c ≤ 1 := by
  have h : 0 < 1 + a + b + c := by positivity
  refine ⟨_, inv_pos.mpr h, fun s hs => ?_⟩
  rw [hs, inv_mul_le_iff₀ h, inv_mul_le_iff₀ h, inv_mul_le_iff₀ h]
  constructor
  · linarith
  constructor <;> linarith

theorem extreme (dim : finrank ℝ E = 3) (ht : ∑ i, τ i < 2)
    (he : M ∈ (slice τ).extremePoints ℝ) (i j : I)
    (hi : 2 ≤ finrank ℝ (range (M i))) (hj : 2 ≤ finrank ℝ (range (M j))) :
    i = j := by
  classical
  by_contra hij
  obtain ⟨hm, ex⟩ := mem_extremePoints_iff_left.mp he
  obtain ⟨p⟩ := plane hi
  obtain ⟨q⟩ := plane hj
  obtain ⟨r⟩ := plane (slack_rank dim ht hm)
  obtain ⟨x, y, z, hsum, hn⟩ := dependence dim p q r
  obtain ⟨a, ha, ea⟩ := p.bound (hm.1 i) x
  obtain ⟨b, hb, eb⟩ := q.bound (hm.1 j) y
  obtain ⟨c, hc, ec⟩ := r.bound hm.2.2 z
  obtain ⟨t, ht', size⟩ := step_size ha hb hc
  let D := fun l => (if l = i then p.dir x else 0) + (if l = j then q.dir y else 0)
  have di : D i = p.dir x := by simp [D, hij]
  have dj : D j = q.dir y := by simp [D, Ne.symm hij]
  have sum : ∑ l, D l = -(r.dir z) := by
    simp only [D, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact eq_neg_of_add_eq_zero_left hsum
  have ok (s : ℝ) (hs : |s| = t) : M + s • D ∈ slice τ := by
    obtain ⟨sa, sb, sc⟩ := size s hs
    refine ⟨fun l => ?_, fun l => ?_, ?_⟩
    · change (M l + s • D l).IsPositive
      by_cases h : l = i
      · rw [h, di]
        exact perturb (hm.1 i) (p.sym x) ea sa
      by_cases h' : l = j
      · rw [h', dj]
        exact perturb (hm.1 j) (q.sym y) eb sb
      simpa [D, h, h'] using hm.1 l
    · change trace ℝ E (M l + s • D l) = τ l
      have dz : trace ℝ E (D l) = 0 := by
        simp [D, apply_ite (trace ℝ E), p.tr, q.tr]
      rw [map_add, map_smul, dz, smul_zero, add_zero, hm.2.1]
    · have h : slack (M + s • D) = slack M + s • r.dir z := by
        simp only [slack, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
          ← Finset.smul_sum, sum, smul_neg]
        abel
      rw [h]
      exact perturb hm.2.2 (r.sym z) ec sc
  have h := ex _ (ok t (abs_of_pos ht')) _ (ok (-t) (by rw [abs_neg, abs_of_pos ht'])) (by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module)
  have dz : D = 0 := (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left ht'.ne'
  rcases hn with hn | hn
  · exact hn (di.symm.trans (by rw [dz]; rfl))
  · exact hn (dj.symm.trans (by rw [dz]; rfl))

end CHSH.Quantum.Rank
