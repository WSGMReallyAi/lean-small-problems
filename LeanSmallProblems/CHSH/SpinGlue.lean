module

public import LeanSmallProblems.CHSH.SpinCorners
public import Mathlib.Analysis.Convex.Radon

/-! # Gluing approximate local caps after a low-dimensional projection -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Module
namespace CHSH.Quantum.Round

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : J → E} {x y z : E} {h r : ℝ}

lemma align (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (pos : τ h < ⟪x, y⟫)
    (hz : ‖z‖ ≤ 1) (lo : q - h ≤ ⟪x, z⟫) (lo' : q - h ≤ |⟪y, z⟫|) :
    q - h ≤ ⟪y, z⟫ := by
  rcases le_abs.mp lo' with a | b
  · exact a
  have e := near_corner hx (neg_unit hy) hz lo (by rw [inner_neg_left]; linarith)
  rw [inner_neg_right] at e
  nlinarith [sq_nonneg ‖z - q • (x + -y)‖]

lemma orient (unit : ∀ i, ⟪n i, n i⟫ = 1) (hc : Local n h) (a : J)
    (far : ∀ i j, τ h < |⟪n i, n j⟫|) :
    ∃ m : J → E, (∀ i, m i = n i ∨ m i = -n i) ∧
      ∀ F : Finset J, F.card ≤ 4 → ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ i ∈ F, q - h ≤ ⟪m i, z⟫ := by
  classical
  let m := fun i => if 0 < ⟪n a, n i⟫ then n i else -n i
  have eq (i) : m i = n i ∨ m i = -n i := by unfold m; split <;> simp
  have same (i) (z : E) : |⟪m i, z⟫| = |⟪n i, z⟫| := by unfold m; split <;> simp
  have u (i) : ⟪m i, m i⟫ = 1 := by
    rcases eq i with e | e <;> rw [e]
    · exact unit i
    exact neg_unit (unit i)
  have pos (i) : τ h < ⟪n a, m i⟫ := by
    have hi := far a i
    unfold m
    split
    · rwa [abs_of_pos (by assumption)] at hi
    rw [inner_neg_right]
    rwa [abs_of_nonpos (le_of_not_gt (by assumption))] at hi
  have acute (i j) : τ h < ⟪m i, m j⟫ := by
    let F : Finset J := {a, i, j}
    have sz : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
    obtain ⟨z, hz, ha, fit⟩ := anchored a (show a ∈ F by simp [F]) hc sz
    have lo (k) (hk : k ∈ F) := align (unit a) (u k) (pos k) hz ha
      ((fit k hk).trans_eq (same k z).symm)
    have e := near_corner (u i) (u j) hz (lo i (by simp [F])) (lo j (by simp [F]))
    have big : τ h < |⟪m i, m j⟫| := by
      rw [same, real_inner_comm, same]
      exact far j i
    rcases lt_abs.mp big with p | p
    · exact p
    nlinarith [sq_nonneg ‖z - q • (m i + m j)‖]
  have fit : Local m h := by
    intro F size
    obtain ⟨z, hz, good⟩ := hc F size
    exact ⟨z, hz, fun i hi => (good i hi).trans_eq (same i z).symm⟩
  refine ⟨m, eq, fun F size => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz, lo, good⟩ := anchored i hi fit size
  exact ⟨z, hz, fun j hj => align (u i) (u j) (acute i j) hz lo (good j hj)⟩

variable (V : Submodule ℝ E) [FiniteDimensional ℝ V]

lemma project (hx : ‖x - (V.orthogonalProjectionOnto x : E)‖ ≤ r) (hz : ‖z‖ ≤ 1) :
    |⟪x, z⟫ - ⟪V.orthogonalProjectionOnto x, V.orthogonalProjectionOnto z⟫| ≤ r := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hx)

theorem glue (unit : ∀ i, ⟪n i, n i⟫ = 1) (hh : 0 ≤ h) (hc : Local n h)
    (dim : finrank ℝ V ≤ 3) (close : ∀ i, ‖n i - (V.orthogonalProjectionOnto (n i) : E)‖ ≤ r) :
    ∃ z : V, ‖z‖ ≤ 1 ∧ ∀ i, q - loss h - r ≤ |⟪V.orthogonalProjectionOnto (n i), z⟫| := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨0, by simp, fun i => isEmptyElim i⟩
  | inr hJ =>
    obtain ⟨a⟩ := hJ
    by_cases far : ∀ i j, τ h < |⟪n i, n j⟫|
    · obtain ⟨m, sign, fit⟩ := orient unit hc a far
      let p := V.orthogonalProjectionOnto
      let K := fun i => Metric.closedBall (0 : V) 1 ∩ {z | q - h - r ≤ ⟪p (m i), z⟫}
      have cv (i) : Convex ℝ (K i) := (convex_closedBall _ _).inter
        (convex_halfSpace_ge (f := fun z => ⟪p (m i), z⟫)
          ⟨fun _ _ => inner_add_right .., fun _ _ => real_inner_smul_right ..⟩ _)
      have cp (i) : IsCompact (K i) := (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_const.inner continuous_id))
      have inter (F : Finset J) (hF : F.card ≤ finrank ℝ V + 1) :
          (⋂ i ∈ F, K i).Nonempty := by
        obtain ⟨z, hz, good⟩ := fit F (by omega)
        refine ⟨p z, mem_iInter₂.mpr fun i hi => ⟨?_, ?_⟩⟩
        · simpa only [Metric.mem_closedBall, dist_zero_right] using
            (V.norm_orthogonalProjectionOnto_apply_le z).trans hz
        have res : ‖m i - (V.orthogonalProjectionOnto (m i) : E)‖ ≤ r := by
          rcases sign i with e | e <;> rw [e]
          · exact close i
          rw [map_neg, Submodule.coe_neg, neg_sub_neg, norm_sub_rev]
          exact close i
        change q - h - r ≤ ⟪V.orthogonalProjectionOnto (m i), V.orthogonalProjectionOnto z⟫
        linarith only [good i hi, (le_abs_self _).trans (project V res hz)]
      obtain ⟨z, hz⟩ := Convex.helly_theorem_compact' cv cp inter
      have good := mem_iInter.mp hz
      refine ⟨z, by simpa using (good a).1, fun i => ?_⟩
      have eq : |⟪p (m i), z⟫| = |⟪p (n i), z⟫| := by
        rcases sign i with e | e <;> simp [e]
      rw [← eq]
      apply le_trans _ ((good i).2.trans (le_abs_self _))
      have ht : 0 ≤ τ h := by unfold τ; have := qpos; positivity
      unfold loss
      linarith [Real.sqrt_nonneg (2 * τ h)]
    push Not at far
    obtain ⟨i, j, small⟩ := far
    obtain ⟨z, hz, fit⟩ := near_pair unit hc i j small
    refine ⟨_, (V.norm_orthogonalProjectionOnto_apply_le z).trans hz, fun k => ?_⟩
    have diff := (abs_sub_abs_le_abs_sub _ _).trans (project V (close k) hz)
    linarith only [diff, fit k]

end CHSH.Quantum.Round
