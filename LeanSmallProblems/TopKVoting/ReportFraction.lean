module

public import LeanSmallProblems.TopKVoting.RandomUpper
public import LeanSmallProblems.TopKVoting.Blocks

/-! # Bounds for the real omission envelope, including the order of its gap from three -/

@[expose] public section
noncomputable section
open Real
namespace TopKVoting.ReportFraction
open Mixed

variable {n k : ℕ} {y u t c : ℝ}

lemma constants : 1 ≤ -log (5/27) ∧
    1 + exp (-1) ≤ (1 - 5/27)*(-log (5/27)) := by
  have ha := log_le_sub_one_of_pos (show (0:ℝ) < 80/81 by norm_num)
  rw [show (5:ℝ)/27 = (80/81)*(3/2^4) by norm_num,
    log_mul (by norm_num) (by norm_num),
    log_div (x := (3:ℝ)) (y := (2:ℝ)^4) (by norm_num) (by norm_num),
    log_pow,exp_neg]
  have hb : (exp 1)⁻¹ ≤ 0.368 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  norm_num
  constructor <;> linarith [log_two_gt_d9,log_three_lt_d9]

lemma parameters (hy : 0 < y) (hy' : y ≤ 1) :
    1 ≤ -log (5/27*y) ∧
    1 + (-log y) + exp (-1) ≤ (1 - 5/27*y)*(-log (5/27*y)) := by
  have h := log_nonpos hy.le hy'
  rw [log_mul (by norm_num) hy.ne']
  refine ⟨by linarith [constants.1],?_⟩
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv] at hh
  have hs := mul_le_mul_of_nonneg_left hh hy.le
  rw [mul_sub,mul_inv_cancel₀ hy.ne',mul_one] at hs
  nlinarith only [constants.2,hs,mul_le_mul_of_nonneg_left constants.1 (sub_nonneg.mpr hy')]

theorem linear [NeZero n] (hk : 1 ≤ k) (hkn : k ≤ n) :
    optimal k n ≤ 3 - 10/27*((k:ℝ)/n) := by
  let a := (k:ℝ)/n
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans hkn
  have ha : 0 < a := div_pos hk' hn
  have ha' : a ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn)
  have h := parameters ha ha'
  have hb := RandomUpper.upper hk hkn (mul_pos (by norm_num : (0:ℝ) < 5/27) ha)
    (by linarith) h.1 (mul_pos ha (exp_pos (-1)))
    (neg_nonneg.mpr (log_nonpos ha.le ha')) (by
      rw [log_mul ha.ne' (exp_pos _).ne',log_exp]; linarith)
    (by rw [show (n:ℝ)*(a*exp (-1)/k) = exp (-1) by unfold a; field_simp]; exact h.2)
  change optimal k n ≤ 3 - 10/27*a
  linarith

/-- Values for all finite elections with at least fraction y reported. -/
def values (y : ℝ) : Set ℝ :=
  {v | ∃ (k n : ℕ) (_ : NeZero n), 1 ≤ k ∧ k ≤ n ∧ y ≤ (k:ℝ)/n ∧ v = optimal k n}

/-- The argument of F is the omission cap, not the reporting floor. -/
def F (x : ℝ) := sSup (values (1-x))

lemma member (hy : y ≤ 1) : optimal 1 1 ∈ values y :=
  ⟨1,1,inferInstance,le_rfl,le_rfl,by simpa,rfl⟩

lemma ceiling {v : ℝ} (h : v ∈ values y) : v ≤ 3 - 10/27*y := by
  obtain ⟨k,n,hn,hk,hkn,hy,rfl⟩ := h
  linarith [linear hk hkn]

lemma bounded (y : ℝ) : BddAbove (values y) := ⟨_,fun _ h => ceiling h⟩

theorem log_bound (hy : 0 < y) (hy' : y ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hl : 1 ≤ -log u)
    (ht : 0 < t) (hc : 0 ≤ c) (htc : -log t ≤ 1 + c)
    (h : 1 + c + t / y ≤ (1 - u) * (-log u)) :
    F (1-y) ≤ 3 - 2*u := by
  unfold F
  rw [sub_sub_cancel]
  apply csSup_le ⟨_,member hy'⟩
  rintro v ⟨k,n,hn,hk,hkn,hr,rfl⟩
  apply RandomUpper.upper hk hkn hu hu' hl ht hc htc
  apply le_trans _ h
  apply add_le_add le_rfl
  rw [show (n:ℝ)*(t/k) = t/((k:ℝ)/n) by rw [div_div_eq_mul_div];ring]
  exact div_le_div_of_nonneg_left ht.le hy hr

theorem uniform (hy : y ≤ 1) : F (1-y) ≤ 3 - 10/27*y := by
  unfold F
  rw [sub_sub_cancel]
  exact csSup_le ⟨_,member hy⟩ fun _ => ceiling

theorem from_blocks [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (hy : y ≤ (k : ℝ) / n) :
    1 + 2*((k+n:ℝ)/(2*k+n:ℝ)) ≤ F (1-y) := by
  unfold F
  rw [sub_sub_cancel]
  have hm : optimal k n ∈ values y := ⟨k,n,inferInstance,hk,hkn.le,hy,rfl⟩
  have hv : 0 ≤ sSup (values y) := le_trans (by linarith [(attained hk hkn.le).1.1] :
    0 ≤ optimal k n) (le_csSup (bounded y) hm)
  apply (ENNReal.ofReal_le_ofReal_iff hv).mp
  apply (Blocks.curve hk hkn).trans
  apply iSup_le
  intro r
  by_cases hr : r = 0
  · simp [Scale.multiple,hr]
  let : NeZero r := ⟨hr⟩
  unfold Scale.multiple
  rw [dite_eq_right hr]
  apply ENNReal.ofReal_le_ofReal
  apply le_csSup (bounded y)
  refine ⟨k*r,n*r,inferInstance,Nat.mul_pos hk (Nat.pos_of_ne_zero hr),
    Nat.mul_le_mul_right r hkn.le,?_,rfl⟩
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (r:ℝ) ≠ 0)]
  exact hy

theorem lower (hy : 0 < y) (hy' : y < 1) :
    3 - 2*y/(1+2*y) ≤ F (1-y) := by
  by_contra! h
  let ε := min (1-y) ((3-2*y/(1+2*y)-F (1-y))/2)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let : NeZero n := ⟨by exact_mod_cast hn'.ne'⟩
  let k := ⌈y*n⌉₊
  have hk : y*n ≤ (k:ℝ) := Nat.le_ceil _
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hm : (k:ℝ) < (y+ε)*n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ y*n by positivity)
    change (k:ℝ) < _ at hh
    linarith [(div_lt_iff₀ he).mp hn]
  have hkn : (k:ℝ) < n := by
    have he' : ε ≤ 1-y := min_le_left _ _
    nlinarith
  have hc := from_blocks (by exact_mod_cast hk' : 1 ≤ k) (by exact_mod_cast hkn : k < n)
    ((le_div_iff₀ hn').mpr hk)
  let a := (k:ℝ)/n
  have ha : 0 < a := by unfold a; positivity
  have ha' : y ≤ a := (le_div_iff₀ hn').mpr hk
  have ha'' : a < y+ε := (div_lt_iff₀ hn').mpr hm
  have heq : 1 + 2*((k+n:ℝ)/(2*k+n:ℝ)) = 3-2*a/(1+2*a) := by
    unfold a
    field_simp
    ring
  rw [heq] at hc
  have he' : ε ≤ (3-2*y/(1+2*y)-F (1-y))/2 := min_le_right _ _
  have hdiff : 2*a/(1+2*a) - 2*y/(1+2*y) ≤ 2*(a-y) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ (1+2*a)*(1+2*y) by nlinarith) (sub_nonneg.mpr ha')]
  linarith

theorem gap (hy : 0 < y) (hy' : y < 1) :
    10/27*y ≤ 3 - F (1-y) ∧ 3 - F (1-y) ≤ 2*y/(1+2*y) :=
  ⟨by linarith [uniform hy'.le], by linarith [lower hy hy']⟩

end TopKVoting.ReportFraction
