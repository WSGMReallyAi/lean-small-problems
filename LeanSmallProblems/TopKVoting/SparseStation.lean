module

public import LeanSmallProblems.TopKVoting.SparseTruncate
public import LeanSmallProblems.TopKVoting.SparseTangent

/-! # A stationary reduction over all unbalanced blocks

A minimum exists on the joint feasible cone at any fixed reports.
At a minimum the mixed cost is nonnegative against every feasible
sheet, and is zero against the minimizer itself. These tests are
necessary at a minimum, not sufficient for local optimality.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseStation
open SparseBlock SparseCone SparseTruncate

variable (B : Block) (c : ℝ)

lemma closedAll {X : Type*} [TopologicalSpace X] {I : Sort*} {F : X → I → Prop}
    (h : ∀ i, IsClosed {x | F x i}) : IsClosed {x | ∀ i, F x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_raw : IsClosed {z : Sheet B | Raw B z} := by
  have he : {z : Sheet B | Raw B z} = Set.Ici 0 ∩
      ({z | ∀ i s a, 0 < B.key i a → z.2.2.1 s a - z.2.1 s ≤ z.2.2.2 i s} ∩
       ({z | ∀ i s a, 0 < B.key i a → B.key i s ≤ B.key i a → z.2.2.1 s a ≤ z.2.2.2 i s} ∩
        {z | ∀ i s a d, 0 < B.key i a → B.key i d ≤ B.key i a →
          z.2.2.1 s a - z.2.2.1 s d ≤ z.2.2.2 i s})) := by
    ext z
    exact ⟨fun h => ⟨h.nn,h.ref,h.front,h.order⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [he]
  refine isClosed_Ici.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals
    repeat' (apply closedAll; intro)
    exact isClosed_le (by fun_prop) (by fun_prop)

lemma closed : IsClosed {z : Sheet B | Feasible B z} := by
  have he : {z : Sheet B | Feasible B z} =
      {z | Raw B z} ∩ {z | ∀ a, 0 ≤ excess B z a} := by
    ext z
    exact ⟨fun h => ⟨h.toRaw,h.col⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  refine (closed_raw B).inter (closedAll fun a => isClosed_le continuous_const ?_)
  unfold excess t b
  fun_prop

lemma continuous_margin : Continuous (margin B c) := by
  unfold margin E cross e b W
  fun_prop

def Minimum (z : Sheet B) :=
  Feasible B z ∧ ∀ y, Feasible B y → margin B c z ≤ margin B c y

theorem minimum (hc : 0 ≤ c) : ∃ z, Minimum B c z := by
  let F : Set (Sheet B) := Set.Icc 0 (ceiling B c) ∩ {z | Feasible B z}
  have he : (0 : Sheet B) ∈ F :=
    ⟨⟨le_rfl,fun _ => nonneg B hc,fun _ => nonneg B hc,
      fun _ _ => nonneg B hc,fun _ _ => nonneg B hc⟩,zero B⟩
  have hk : IsCompact F := isCompact_Icc.inter_right (closed B)
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn ⟨0,he⟩ (continuous_margin B c).continuousOn
  refine ⟨z,hz.2,fun y hy => ?_⟩
  rcases le_total (margin B c y) 0 with hn|hn
  · obtain ⟨u,hu,hf,hh⟩ := reduce hc hy hn
    exact (hm (show u ∈ F from ⟨hu,hf⟩)).trans hh
  have he0 : margin B c 0 = 0 := by simp [margin,E,cross,b,W]
  exact (hm he).trans (he0.le.trans hn)

def linearAt (z y : Sheet B) :=
  cross B z y + cross B y z + b B y - c * W B y

def Stationary (z : Sheet B) :=
  Feasible B z ∧ linearAt B c z z = 0 ∧ ∀ y, Feasible B y → 0 ≤ linearAt B c z y

lemma expansion (z y : Sheet B) (r : ℝ) :
    margin B c (z + r • y) - margin B c z =
      r * (linearAt B c z y + r * E B y) := by
  rw [margin,margin,E_add,E_smul,cross_smul_left,cross_smul_right,b_add,b_smul,W_add,W_smul]
  unfold linearAt
  ring

lemma right_sign {d e : ℝ} (he : 0 ≤ e)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * (d + t * e)) : 0 ≤ d := by
  by_contra! hn
  let t := min 1 (-d/(e+1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hn) (by linarith))
  have hl := (le_div_iff₀ (show 0 < e+1 by linarith)).mp (show t ≤ -d/(e+1) from min_le_right _ _)
  have hh := nonneg_of_mul_nonneg_right (h t ht (min_le_left _ _)) ht
  linarith

variable {B c} {z : Sheet B}

theorem derivative (hz : Minimum B c z) (y : Sheet B) (hy : Feasible B y) :
    0 ≤ linearAt B c z y := by
  apply right_sign (E0 hy)
  intro r hr _
  rw [← expansion,sub_nonneg]
  exact hz.2 _ (hz.1.add (hy.smul hr.le))

theorem stationary (hz : Minimum B c z) : Stationary B c z := by
  refine ⟨hz.1,le_antisymm ?_ (derivative hz z hz.1),derivative hz⟩
  rw [← neg_nonneg]
  apply right_sign (E0 hz.1)
  intro r _hr hu
  have he := hz.2 _ (hz.1.smul (sub_nonneg.mpr hu))
  rw [margin,margin,E_smul,W_smul,b_smul] at he
  unfold linearAt
  change 0 ≤ r * (-(E B z + E B z + b B z - c * W B z) + r * E B z)
  linarith only [he]

theorem balance (hz : Stationary B c z) : 2 * E B z + b B z = c * W B z := by
  have he := hz.2.1
  unfold linearAt at he
  rw [two_mul]
  exact sub_eq_zero.mp he

theorem margin_eq (hz : Stationary B c z) : margin B c z = -E B z := by
  rw [margin,← balance hz]
  ring

/-- At fixed reports the minimum score is the negative of the largest
stationary energy. Stationary points that are not minima do no harm. -/
theorem extremum (B : Block) (hc : 0 ≤ c) :
    ∃ z, Stationary B c z ∧ Minimum B c z ∧
      ∀ y, Stationary B c y → E B y ≤ E B z := by
  obtain ⟨z,hz⟩ := minimum B c hc
  refine ⟨z,stationary hz,hz,fun y hy => ?_⟩
  have he := hz.2 y hy.1
  rw [margin_eq hy,margin_eq (stationary hz)] at he
  exact neg_le_neg_iff.mp he

theorem uniform_iff (hc : 0 ≤ c) (d : ℝ) :
    (∀ B : Block, c * B.W ≤ B.E + B.b + d * B.T) ↔
    ∀ (B : Block) (z : Sheet B), Stationary B c z → E B z ≤ d * B.T := by
  constructor
  · intro h B z hz
    have hu := h (fromSheet hz.1)
    rw [from_energy] at hu
    change c * W B z ≤ _ + b B z + d * B.T at hu
    linarith only [hu,balance hz]
  intro h B
  obtain ⟨z,hz,hm,_⟩ := extremum B hc
  have he := hm.2 _ (admissible B)
  rw [margin_eq hz,margin,initial_E] at he
  change _ ≤ B.E + B.b - c * B.W at he
  linarith only [he,h B z hz]

/-- Exact stationary reformulation of the uniform half-coefficient bound. -/
theorem target_iff : SparseCover.Uniform (5 / 12) ↔
    ∀ (B : Block) (z : Sheet B), Stationary B (7/2) z → E B z ≤ 15/4 * B.T := by
  rw [← uniform_iff (by norm_num : (0:ℝ) ≤ 7/2),SparseTangent.target_iff]
  constructor <;> intro h B <;> linarith only [h B]

end TopKVoting.SparseStation
