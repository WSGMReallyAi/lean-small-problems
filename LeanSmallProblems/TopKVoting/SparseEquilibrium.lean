module

public import LeanSmallProblems.TopKVoting.SparseRows

/-! # Complementarity across arbitrary reports, weights and shared radii -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseEquilibrium
open SparseBlock SparseCone SparseStation SparseMultiplier SparseRows

variable (B : Block) (c : ℝ) (z : Sheet B) (g : B.A → ℝ)

structure Certificate : Prop extends Tests B c z g where
  feasible : Feasible B z
  voter_eq : ∀ i, z.1 i * slack B c z g i = 0
  name_eq : ∀ a, g a * excess B z a = 0
  row_eq : ∀ s, actual B z g z s = 0

variable {B c z g}

theorem Certificate.stationary (h : Certificate B c z g) : Stationary B c z := by
  have hd := (price_iff B c z).mpr ⟨g,h.toTests.price⟩
  refine ⟨h.feasible,?_,hd⟩
  have he := split_score B c z g z
  simpa only [h.voter_eq,h.name_eq,h.row_eq,sum_const_zero,sub_zero,add_zero] using he

theorem certify (hz : Stationary B c z) (hg : Price B c z g) : Certificate B c z g := by
  have ht := tests_iff.mp hg
  have hc := contact hz hg
  have hv i : 0 ≤ z.1 i * slack B c z g i := mul_nonneg (hz.1.nn.1 i) (ht.voter i)
  have hr s : 0 ≤ actual B z g z s := ht.world _ _ _ _ (allowed hz.1.toRaw s)
  have he := split_score B c z g z
  simp only [hz.2.1,hc,sum_const_zero,sub_zero] at he
  have hw := sum_nonneg (s := univ) fun i _ => hv i
  have hs := sum_nonneg (s := univ) fun s _ => hr s
  refine ⟨ht,hz.1,fun i => le_antisymm ?_ (hv i),hc,fun s => le_antisymm ?_ (hr s)⟩
  · linarith only [he,hs,single_le_sum (fun j _ => hv j) (mem_univ i)]
  linarith only [he,hw,single_le_sum (fun j _ => hr j) (mem_univ s)]

theorem certified_iff : Stationary B c z ↔ ∃ g, Certificate B c z g := by
  refine ⟨fun hz => ?_,fun ⟨_,hg⟩ => hg.stationary⟩
  obtain ⟨g,hg⟩ := (price_iff B c z).mp hz.2.2
  exact ⟨g,certify hz hg⟩

theorem Certificate.positive (h : Certificate B c z g) (i : B.V) (hi : 0 < z.1 i) :
    e B z i + listed B g i = c :=
  sub_eq_zero.mp ((mul_eq_zero.mp (h.voter_eq i)).resolve_left hi.ne')

theorem Certificate.total (h : Certificate B c z g) :
    ∑ a, g a * t B z a = E B z + b B z := by
  have he : (∑ i, z.1 i * slack B c z g i) = 0 := sum_eq_zero fun i _ => h.voter_eq i
  simp only [slack,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,voters,
    ← sum_mul] at he
  have hb := balance h.stationary
  unfold E W cross at *
  linarith only [he,hb]

theorem limits (h : Tests B c z g) (s : B.A) :
    W B z - 1 ≤ ∑ a, g a ∧ ∑ a, g a ≤ W B z := by
  have hl := h.world s 1 0 0 ⟨zero_le_one,fun _ => le_rfl,fun _ => le_rfl,
    by simp,by simp,by simp⟩
  have hu := h.world s 0 1 1 ⟨le_rfl,fun _ => zero_le_one,fun _ => zero_le_one,
    by simp,by simp,by simp⟩
  simp only [row,Pi.zero_apply,Pi.one_apply,mul_one,mul_zero,sum_const_zero] at hl hu
  unfold W at *
  constructor <;> linarith only [hl,hu]

/-- The target inequality can be tested exactly on the equality systems.
Feasibility of a certificate does not assert global optimality. -/
theorem target : SparseCover.Uniform (5/12) ↔
    ∀ (B : Block) (z : Sheet B) (g : B.A → ℝ), Certificate B (7/2) z g →
      E B z ≤ 15/4 * B.T := by
  rw [SparseStation.target_iff]
  refine ⟨fun h B z _ hg => h B z hg.stationary,fun h B z hz => ?_⟩
  obtain ⟨g,hg⟩ := certified_iff.mp hz
  exact h B z g hg

end TopKVoting.SparseEquilibrium
