module

public import LeanSmallProblems.CHSH.SpinGlobal
public import Mathlib.Analysis.Convex.Radon

/-! # Four axes suffice for the global compression test -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Module
namespace CHSH.Quantum.Global
open Spin

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : J → E} {x y z : E}

lemma corner (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1)
    (hz : ‖z‖ ≤ 1) (a : √(1 / 2) ≤ ⟪x, z⟫) (b : √(1 / 2) ≤ ⟪y, z⟫) :
    0 ≤ ⟪x, y⟫ ∧ (⟪x, y⟫ = 0 → z = √(1 / 2) • (x + y)) := by
  have h : ⟪z - √(1 / 2) • (x + y), z - √(1 / 2) • (x + y)⟫ ≤ ⟪x, y⟫ := by
    have hn : ⟪z, z⟫ ≤ 1 := by rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg z]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, real_inner_comm x z, real_inner_comm y z,
      real_inner_comm x y, hx, hy]
    have eq := Real.sq_sqrt (show (0:ℝ) ≤ 1 / 2 by norm_num)
    have lo := mul_le_mul_of_nonneg_left (add_le_add a b) (Real.sqrt_nonneg (1 / 2))
    linarith only [hn, lo, eq, congrArg (fun t : ℝ => t * ⟪x, y⟫) eq]
  exact ⟨real_inner_self_nonneg.trans h, fun e =>
    sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (le_antisymm (h.trans e.le) real_inner_self_nonneg))⟩

def LocalCap (n : J → E) : Prop :=
  ∀ F : Finset J, F.card ≤ 4 → ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ j ∈ F, 1 / 2 ≤ ⟪n j, z⟫ ^ 2

lemma anchored {F : Finset J} (a : J) (ha : a ∈ (F : Finset J)) (hc : LocalCap n)
    (hf : F.card ≤ 4) :
    ∃ z : E, ‖z‖ ≤ 1 ∧ √(1 / 2) ≤ ⟪n a, z⟫ ∧ ∀ j ∈ F, 1 / 2 ≤ ⟪n j, z⟫ ^ 2 := by
  obtain ⟨z, hz, h⟩ := hc F hf
  by_cases s : 0 ≤ ⟪n a, z⟫
  · exact ⟨z, hz, Real.sqrt_le_iff.mpr ⟨s, h a ha⟩, h⟩
  refine ⟨-z, by simpa, Real.sqrt_le_iff.mpr ?_, fun i hi => ?_⟩
  · rw [inner_neg_right, neg_sq]
    exact ⟨by linarith, h a ha⟩
  · simpa using h i hi

lemma orthogonal_cap (unit : ∀ i, ⟪n i, n i⟫ = 1) (hc : LocalCap n)
    (a b : J) (ab : ⟪n a, n b⟫ = 0) : Covered n := by
  classical
  have norm (v : E) (hv : ⟪v, v⟫ = 1) (av : ⟪n a, v⟫ = 0) :
      ‖√(1 / 2) • (n a + v)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right, unit, hv, real_inner_comm (n a) v,
      av, ← mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  by_contra bad
  have miss (v : E) (hv : ⟪v, v⟫ = 1) (av : ⟪n a, v⟫ = 0) :
      ∃ j, ¬ 1 / 2 ≤ ⟪n j, √(1 / 2) • (n a + v)⟫ ^ 2 := by
    exact not_forall.mp (fun h => bad ⟨_, norm v hv av, h⟩)
  have neg : ⟪-n b, -n b⟫ = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg, unit]
  have perp : ⟪n a, -n b⟫ = 0 := by simp [ab]
  obtain ⟨i, hi⟩ := miss _ (unit b) ab
  obtain ⟨j, hj⟩ := miss _ neg perp
  let F : Finset J := {a, b, i, j}
  have sz : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  obtain ⟨z, hz, ha, h⟩ := anchored a (show a ∈ F by simp [F]) hc sz
  have hb := h b (by simp [F])
  by_cases s : 0 ≤ ⟪n b, z⟫
  · have e := (corner (unit a) (unit b) hz ha (Real.sqrt_le_iff.mpr ⟨s, hb⟩)).2 ab
    exact hi (e ▸ h i (by simp [F]))
  · have lo : √(1 / 2) ≤ ⟪-n b, z⟫ := by
      rw [inner_neg_left, Real.sqrt_le_iff, neg_sq]
      exact ⟨by linarith, hb⟩
    have e := (corner (unit a) neg hz ha lo).2 perp
    exact hj (e ▸ h j (by simp [F]))

lemma align (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (p : 0 < ⟪x, y⟫)
    (hz : ‖z‖ ≤ 1) (a : √(1 / 2) ≤ ⟪x, z⟫) (b : 1 / 2 ≤ ⟪y, z⟫ ^ 2) : √(1 / 2) ≤ ⟪y, z⟫ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨?_, b⟩
  by_contra! h
  have q : √(1 / 2) ≤ ⟪-y, z⟫ := by
    rw [inner_neg_left, Real.sqrt_le_iff, neg_sq]
    exact ⟨by linarith, b⟩
  have hn := (corner hx (y := -y) (by rw [inner_neg_left, inner_neg_right, neg_neg, hy]) hz a q).1
  rw [inner_neg_right] at hn
  linarith

lemma acute_family (unit : ∀ i, ⟪n i, n i⟫ = 1) (hc : LocalCap n)
    (a : J) (reg : ∀ i, ⟪n a, n i⟫ ≠ 0) :
    ∃ m : J → E, (∀ i z, ⟪m i, z⟫ ^ 2 = ⟪n i, z⟫ ^ 2) ∧ ∀ i j, 0 ≤ ⟪m i, m j⟫ := by
  classical
  let m := fun i => if 0 < ⟪n a, n i⟫ then n i else -n i
  have eq (i) (z : E) : ⟪m i, z⟫ ^ 2 = ⟪n i, z⟫ ^ 2 := by unfold m; split <;> simp
  have u (i) : ⟪m i, m i⟫ = 1 := by
    unfold m
    split <;> simp only [inner_neg_left, inner_neg_right, neg_neg, unit]
  have pos (i) : 0 < ⟪n a, m i⟫ := by
    unfold m
    split
    · assumption
    rw [inner_neg_right]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) (reg i))
  refine ⟨m, eq, fun i j => ?_⟩
  let F : Finset J := {a, i, j}
  have sz : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))
  obtain ⟨z, hz, ha, h⟩ := anchored a (show a ∈ F by simp [F]) hc sz
  have lo (k) (hk : k ∈ F) := align (unit a) (u k) (pos k) hz ha
    ((h k hk).trans_eq (eq k z).symm)
  exact (corner (u i) (u j) hz (lo i (by simp [F])) (lo j (by simp [F]))).1

theorem cap_of_local [FiniteDimensional ℝ E] (dim : finrank ℝ E ≤ 3)
    (unit : ∀ i, ⟪n i, n i⟫ = 1) (hc : LocalCap n) : Covered n := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨0, by simp, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨a⟩ := h
    by_cases reg : ∀ i, ⟪n a, n i⟫ ≠ 0
    · obtain ⟨m, eq, acute⟩ := acute_family unit hc a reg
      let K := fun i => Metric.closedBall (0 : E) 1 ∩ {z | √(1 / 2) ≤ ⟪m i, z⟫}
      have cv (i) : Convex ℝ (K i) := (convex_closedBall _ _).inter
        (convex_halfSpace_ge (f := fun z => ⟪m i, z⟫)
          ⟨fun _ _ => inner_add_right .., fun _ _ => real_inner_smul_right ..⟩ _)
      have cp (i) : IsCompact (K i) := (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_const.inner continuous_id))
      have inter (F : Finset J) (hF : F.card ≤ finrank ℝ E + 1) :
          (⋂ i ∈ F, K i).Nonempty := by
        obtain ⟨z, hz, fit⟩ := hc F (by omega)
        obtain ⟨y, hy, bound⟩ := Balance.reflect acute z
        refine ⟨y, mem_iInter₂.mpr fun i hi => ⟨?_, ?_⟩⟩
        · simpa only [Metric.mem_closedBall, dist_zero_right] using hy.trans hz
        · apply le_trans _ (bound i)
          rw [Real.sqrt_le_iff, sq_abs, eq]
          exact ⟨abs_nonneg _, fit i hi⟩
      obtain ⟨z, hz⟩ := Convex.helly_theorem_compact' cv cp inter
      have h := mem_iInter.mp hz
      refine ⟨z, by simpa using (h a).1, fun i => ?_⟩
      rw [← eq i]
      exact (Real.sqrt_le_iff.mp (h i).2).2
    push Not at reg
    obtain ⟨b, ab⟩ := reg
    exact orthogonal_cap unit hc a b ab

/-- Two copies of at most four original labels, in the full ambient space. -/
def FourTests (n : J → E) : Prop :=
  ∀ F : Finset J, F.card ≤ 4 → Two (fun j : F => n j)

theorem small_of_four (unit : ∀ j, ⟪n j, n j⟫ = 1) (h : FourTests n) : Small n := by
  classical
  let d := fun F : Finset J => finrank ℝ (piece n F)
  let S := {k : ℕ | ∃ F : Finset J, F.card ≤ 4 ∧ F.card ≤ k ∧ d F = k}
  have ne : S.Nonempty := ⟨d ∅, ∅, by simp, by simp, rfl⟩
  have b : 3 ∈ upperBounds S := by
    rintro k ⟨F, hf, _, rfl⟩
    obtain ⟨⟨V, fd, dim, mem⟩, _⟩ :=
      (classification (n := fun j : F => n j) (fun j => unit j)).mp (h F hf)
    have inc : piece n F ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      exact mem ⟨j, hj⟩)
    exact (Submodule.finrank_mono inc).trans dim
  have best := Nat.sSup_mem ne (show BddAbove S from ⟨3, b⟩)
  have top := b best
  obtain ⟨F, _, size, eq⟩ := best
  refine ⟨piece n F, inferInstance, eq.le.trans top, fun j => ?_⟩
  have inc : piece n F ≤ piece n (insert j F) := Submodule.span_mono
    (image_mono (by simp))
  have le : d (insert j F) ≤ d F := by
    by_contra! lt
    have sz := Finset.card_insert_le j F
    have m : d (insert j F) ∈ S := ⟨insert j F, by omega, by omega, rfl⟩
    have := le_csSup (show BddAbove S from ⟨3, b⟩) m
    omega
  rw [Submodule.eq_of_le_of_finrank_le inc le]
  exact Submodule.subset_span (mem_image_of_mem n (Finset.mem_insert_self _ _))

theorem four_iff (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    FourTests n ↔ Small n ∧ Covered n := by
  constructor
  · intro h
    have sm := small_of_four unit h
    refine ⟨sm, ?_⟩
    obtain ⟨V, fd, dim, mem⟩ := sm
    let m := fun j => (⟨n j, mem j⟩ : V)
    have localCap : LocalCap m := by
      intro F hf
      obtain ⟨_, z, hz, fit⟩ :=
        (classification (n := fun j : F => n j) (fun j => unit j)).mp (h F hf)
      refine ⟨V.orthogonalProjectionOnto z,
        (V.norm_orthogonalProjectionOnto_apply_le z).trans hz, fun i hi => ?_⟩
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact fit ⟨i, hi⟩
    obtain ⟨z, hz, fit⟩ := cap_of_local dim (n := m) unit localCap
    exact ⟨z.val, hz, fit⟩
  · rintro ⟨⟨V, fd, dim, mem⟩, z, hz, fit⟩ F _
    exact (classification (n := fun j : F => n j) (fun j => unit j)).mpr
      ⟨⟨V, fd, dim, fun j => mem j⟩, z, hz, fun j => fit j⟩

theorem universal_iff_four (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Universal n ↔ FourTests n :=
  (universal_iff unit).trans (four_iff unit).symm

universe u
theorem four_witness {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {a : J → D} (unit : ∀ j, ⟪a j, a j⟫ = 1) (bad : ¬ (Small a ∧ Covered a)) :
    ∃ F : Finset J, F.card ≤ 4 ∧ ∃ v,
      Spin.Feasible.{u} Prod.fst (fun j : Bool × F => a j.2) v ∧
        ¬ Compressed Prod.fst (fun j : Bool × F => a j.2) v := by
  have h := mt (four_iff unit).mp bad
  unfold FourTests Two at h
  push Not at h
  exact h

end CHSH.Quantum.Global
