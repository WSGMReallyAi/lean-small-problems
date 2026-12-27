module

public import LeanSmallProblems.TopKVoting.SparseReturn
public import LeanSmallProblems.TopKVoting.SparseFiveSixths
public import LeanSmallProblems.TopKVoting.CutFloor

/-! # Exact first-order variational formula at vanishing reporting fraction

The infimum is over genuine finite elections and compact matrices.
The limit is taken over all positive real floors y, with no restriction
to a sequence or a fixed number of ballots. The numerical value of
this infimum is a further question.
-/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace TopKVoting.SparseCoefficient
open SparseDual SparseMatrix SparseCopyRate SparseCover SparseBlock

def ratios : Set ℝ :=
  {q | ∃ (V : Type) (_ : Fintype V) (k n : ℕ) (_ : NeZero n),
    0 < k ∧ k < n ∧ ∃ (E : Election V k n) (Y : Table n), Y ∈ domain E ∧
      2 * (price E Y - 1) / ((k : ℝ) / n) = q}

/-- The coefficient given without taking an omission limit. -/
def C := sInf ratios

def exampleElection : Election Unit 1 2 where
  b _ := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  d := 1
  w _ := 1
  w0 _ := zero_le_one
  w1 := by simp
  omit_d _ _ := by change (0:Fin 2) ≠ 1;decide

lemma contains : ratios.Nonempty := by
  obtain ⟨Y,hY⟩ := SparseMatrix.nonempty exampleElection ⟨0,by simp [exampleElection]⟩
  exact ⟨_,Unit,inferInstance,1,2,inferInstance,by decide,by decide,exampleElection,Y,hY,rfl⟩

lemma nonnegative : ∀ t ∈ ratios, 0 ≤ t := by
  rintro _ ⟨V,iv,k,n,hn,hk,_,E,Y,hY,rfl⟩
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (SparseMatrix.floor E hk hY)))
    (by positivity)

lemma zero_le : 0 ≤ C := le_csInf contains nonnegative
lemma bounded : BddBelow ratios := ⟨0,fun _ h => nonnegative _ h⟩

variable {c : ℝ}
theorem uniform : Uniform c ↔ 2 * c ≤ C := by
  constructor
  · intro h
    apply le_csInf contains
    rintro _ ⟨V,iv,k,n,hn,hk,hkn,E,Y,hY,rfl⟩
    have hv : 0 < (k:ℝ) / n := div_pos (by exact_mod_cast hk) (by exact_mod_cast hk.trans hkn)
    rw [le_div_iff₀ hv]
    have ht := (compact_iff E).mp (h V k n hk hkn E) Y hY
    rw [mul_div_assoc] at ht
    linarith only [ht]
  intro h V iv k n hn hk hkn E
  apply (compact_iff E).mpr
  intro Y hY
  have he : 2 * c ≤ 2 * (price E Y - 1) / ((k:ℝ) / n) :=
    h.trans (csInf_le bounded ⟨V,iv,k,n,hn,hk,hkn,E,Y,hY,rfl⟩)
  rw [le_div_iff₀ (div_pos (by exact_mod_cast hk) (by exact_mod_cast hk.trans hkn))] at he
  rw [mul_div_assoc]
  linarith only [he]

lemma below {a : ℝ} (ha : a < C) : ∀ᶠ y : ℝ in 𝓝[>] 0, a < gap y := by
  by_cases h : 0 < a
  · obtain ⟨b,hb,hb'⟩ := exists_between ha
    have hc : 0 < C/2 := by linarith
    have hu : Uniform (C/2) := uniform.mpr (by linarith)
    filter_upwards [SparseReturn.eventual hc hu (a:=b/2) (by linarith) (by linarith)] with y hy
    linarith only [hb,hy]
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with y hy hy'
  change 0 < y at hy
  have hu := ReportFraction.uniform hy'.le
  rw [gap,lt_div_iff₀ hy]
  linarith only [hu,hy,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hy.le]

lemma above {b : ℝ} (hb : C < b) : ∀ᶠ y : ℝ in 𝓝[>] 0, gap y < b := by
  obtain ⟨t,⟨V,iv,k,n,hn,hk,hkn,E,Y,hY,rfl⟩,ht⟩ := exists_lt_of_csInf_lt contains hb
  exact SparseCopyRate.eventually hk hkn.le hY ht

theorem tendsto : Tendsto (fun y : ℝ => (3 - ReportFraction.F (1 - y)) / y)
    (𝓝[>] 0) (𝓝 C) := tendsto_order.mpr ⟨fun _ => below,fun _ => above⟩

theorem band : 2 * exp (-1) ≤ C ∧ C ≤ 5 / 6 := by
  constructor
  · by_contra! he
    obtain ⟨a,ha,ha'⟩ := exists_between he
    obtain ⟨y,hy,hz⟩ := ((above ha).and
      (SparseFiveSixths.band (zero_le.trans_lt ha) ha' (by norm_num : (5:ℝ)/6 < 1))).exists
    exact hy.not_ge hz.1
  by_contra! he
  obtain ⟨b,hb,hb'⟩ := exists_between he
  obtain ⟨y,hy,hz⟩ := ((below hb').and (SparseFiveSixths.band (exp_pos (-1))
    (by linarith only [exp_pos (-1)]) hb)).exists
  exact hy.not_ge hz.2

theorem equality : C = 5 / 6 ↔ Uniform (5 / 12) := by
  rw [uniform]
  constructor <;> intro h <;> linarith only [h,band.2]

open SparseProjection SparseCone SparseOffers in
theorem exact_cuts : C = 5 / 6 ↔
    ∀ (P : Block) (ne : Nonempty P.A), ∃ F : P.A → SparseProjection.Table P,
      (∀ s, Covers P s P.w (CutFloor.lower P ne F) 1 (F s)) ∧
      7 / 2 * P.W - 15 / 4 * P.T ≤ dot (CutFloor.lower P ne F) (t P (original P)) :=
  equality.trans CutFloor.target

end TopKVoting.SparseCoefficient
