module

public import LeanSmallProblems.CHSH.SpinWidth
public import LeanSmallProblems.CHSH.SpinRounding

/-! # Geometric infima and operational tolerances -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Width

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {δ : ℝ}

def Approximable (n : J → E) (r : ℝ) : Prop :=
  ∃ m : J → E, (∀ i, ‖m i‖ = 1) ∧ Paper.Region m ∧ ∀ i, ‖n i - m i‖ ≤ r

def width (n : J → E) := sInf {r | 0 ≤ r ∧ Within n r}
def distance (n : J → E) := sInf {r | 0 ≤ r ∧ Approximable n r}
def localError (n : J → E) := sInf {r | 0 ≤ r ∧ FourNear n r}
def worst (n : J → E) := sInf {r | 0 ≤ r ∧ Guarantee.{u, v, l, i} n r}

lemma exact_two (unit : ∀ i, ⟪n i, n i⟫ = 1) : Approximable n 2 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl empty =>
    exact ⟨n, fun i => isEmptyElim i, Paper.region_iff.mpr
      ⟨⟨⊥, inferInstance, by simp, fun i => isEmptyElim i⟩, 0, by simp, fun i => isEmptyElim i⟩,
      fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨a⟩ := ne
    have norm (i) := Paper.inner_unit.mp (unit i)
    refine ⟨fun _ => n a, fun _ => norm a, Paper.region_iff.mpr
      ⟨⟨ℝ ∙ n a, inferInstance, ?_, fun _ => Submodule.mem_span_singleton_self _⟩,
       n a, (norm a).le, fun _ => by rw [unit]; norm_num⟩, fun i => ?_⟩
    · exact (finrank_span_le_card ({n a} : Set E)).trans (by simp)
    · exact (norm_sub_le _ _).trans (by rw [norm, norm]; norm_num)

lemma metric_glb {P : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c) (h : P c) :
    IsGLB {r | 0 ≤ r ∧ P r} (sInf {r | 0 ≤ r ∧ P r}) :=
  isGLB_csInf ⟨c, hc, h⟩ ⟨0, fun _ hr => hr.1⟩

lemma dist_glb (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    IsGLB {r | 0 ≤ r ∧ Approximable n r} (distance n) :=
  metric_glb (by norm_num : (0:ℝ) ≤ 2) (exact_two unit)

lemma width_one (unit : ∀ i, ⟪n i, n i⟫ = 1) : Within n 1 := by
  exact ⟨⊥, inferInstance, by simp, fun i => by simp [Paper.inner_unit.mp (unit i)]⟩

lemma width_glb (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    IsGLB {r | 0 ≤ r ∧ Within n r} (width n) :=
  metric_glb zero_le_one (width_one unit)

theorem local_optimum (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    localError n ∈ Set.Icc (0 : ℝ) 1 ∧
      IsLeast {r | 0 ≤ r ∧ FourNear n r} (localError n) := by
  have h : ∃ d ∈ Set.Icc (0 : ℝ) 1, IsLeast {r | 0 ≤ r ∧ FourNear n r} d := by
    apply minimum
    · rintro F size _ ⟨H, g, sp, s, rfl⟩
      exact near_one (fun j => unit j.2) (s.abs_entry (fun j => unit j.2))
    · intro d e h le F size t ht
      exact (h F size t ht).mono le
    · intro d hd h F size t ht
      exact closed (fun j => unit j.2) hd (fun e he => h e he F size t ht)
  obtain ⟨d, hd, best⟩ := h
  unfold localError
  rw [best.csInf_eq]
  exact ⟨hd, best⟩

theorem worst_optimum (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    worst.{u,v,l,i,j} n ∈ Set.Icc (0 : ℝ) 1 ∧
      IsLeast {r | 0 ≤ r ∧ Guarantee.{u,v,l,i} n r} (worst.{u,v,l,i,j} n) := by
  obtain ⟨d, hd, best⟩ := universal_optimum.{u,v,l,i,j} unit
  unfold worst
  rw [best.csInf_eq]
  exact ⟨hd, best⟩

theorem local_le_worst (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    localError n ≤ worst.{u,u,j,0,j} n := by
  obtain ⟨hd, h⟩ := (worst_optimum.{u,u,j,0,j} unit).2.1
  exact (local_optimum unit).2.2 ⟨hd, fun F _ t ht =>
    h (Bool × F) Bool (fun a => a.2) Prod.fst t ht⟩

theorem worst_le_dist (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    worst.{u,v,l,i,j} n ≤ min 1 (2 * distance n) := by
  obtain ⟨h, best⟩ := worst_optimum.{u,v,l,i,j} unit
  refine le_min h.2 ?_
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (dist_glb unit).2
  rintro r ⟨hr, m, um, good, close⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  refine best.2 ⟨by positivity, ?_⟩
  rintro L I f o _ ⟨H, g, sp, s, rfl⟩
  exact nearby_exact um good close f s

lemma width_bound (unit : ∀ i, ⟪n i, n i⟫ = 1) (hd : 0 ≤ δ) (tests : FourNear n δ) :
    width n ^ 18 ≤ 2 ^ 39 * δ := by
  let a := (2 ^ 39 * δ) ^ ((18 : ℝ)⁻¹)
  have ha : 0 ≤ a := by unfold a; positivity
  have eq : a ^ 18 = 2 ^ 39 * δ :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide : (18 : ℕ) ≠ 0)
  have glb := width_glb unit
  have lo : 0 ≤ width n := glb.2 (fun _ h => h.1)
  have hi : width n ≤ 1 := glb.1 ⟨zero_le_one, width_one unit⟩
  rw [← eq]
  apply pow_le_pow_left₀ lo
  by_contra! bad
  obtain ⟨r, ar, rw'⟩ := exists_between bad
  have hr := ha.trans_lt ar
  have big := obstruction unit tests hr (rw'.le.trans hi) hd
    (fun h => rw'.not_ge (glb.1 ⟨hr.le, h⟩))
  exact (pow_lt_pow_left₀ ar ha (by decide : (18 : ℕ) ≠ 0)).not_ge (big.trans_eq eq.symm)

end CHSH.Quantum.Error
