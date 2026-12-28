module

public import LeanSmallProblems.Erdos677.CutSeries

/-!
# 有符号乘积的两个高度来源

保留每个因子所跨越的指数差。若实数处的差比整分母的间隔更小，就得到
精确等式。此处不要求矩阵有秩，也不预设每个格非平凡。
-/

@[expose] public section
namespace Erdos677.CutCost
open Finset Real CutSeries

variable {ι : Type*} {x y c d : ℝ}

def cert (x c : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = log a - log b ∧ log a + log b ≤ c

theorem add (hx : cert x c) (hy : cert y d) : cert (x + y) (c + d) := by
  obtain ⟨a,b,ha,hb,rfl,h⟩ := hx
  obtain ⟨u,v,hu,hv,rfl,h'⟩ := hy
  refine ⟨a*u,b*v,by positivity,by positivity,?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  constructor <;> linarith

theorem neg (hx : cert x c) : cert (-x) c := by
  obtain ⟨a,b,ha,hb,rfl,h⟩ := hx
  exact ⟨b,a,hb,ha,neg_sub _ _,(add_comm _ _).trans_le h⟩

theorem sum {S : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ S, cert (f i) (g i)) :
    cert (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact add (h _ (mem_insert_self _ _)) (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem power {a : ℕ} (ha : 0 < a) (w : ℤ) :
    cert ((w : ℝ) * log a) (|(w : ℝ)| * log a) := by
  have hp (l : ℕ) : cert ((l : ℝ) * log a) ((l : ℝ) * log a) := by
    refine ⟨a ^ l, 1, pow_pos ha _, by simp, ?_⟩
    simp [log_pow]
  cases w with
  | ofNat n => simpa using hp n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg _), neg_mul]
    exact neg (hp (n+1))

private lemma gap {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    exp (-(log a + log b)) ≤ |log a - log b| := by
  have hpa : 0 < (a : ℝ) := by positivity
  have hpb : 0 < (b : ℝ) := by have := ha.trans hb; positivity
  have hp : (a : ℝ) + 1 ≤ b := by exact_mod_cast hb
  rw [exp_neg, exp_add, exp_log hpa, exp_log hpb]
  have hh := log_le_sub_one_of_pos (div_pos hpa hpb)
  rw [log_div hpa.ne' hpb.ne'] at hh
  calc
    _ ≤ (b : ℝ)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le hpb (le_mul_of_one_le_left hpb.le (by exact_mod_cast ha))
    _ ≤ 1 - a / (b : ℝ) := by
      rw [← one_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hpb]
      linarith
    _ ≤ _ := by linarith [neg_le_abs (log a - log b)]

theorem force (hx : cert x c) (h : |x| < exp (-c)) : x = 0 := by
  obtain ⟨a,b,ha,hb,rfl,hc⟩ := hx
  have h' := h.trans_le (exp_le_exp.mpr (neg_le_neg hc))
  rcases lt_trichotomy a b with h₁|h₁|h₁
  · exact False.elim (h'.not_ge (gap ha h₁))
  · simp [h₁]
  · rw [abs_sub_comm, add_comm] at h'
    exact False.elim (h'.not_ge (gap hb h₁))

/-- 通用形式。每个整数因子只按照两组指数之差收取一次代价。 -/
theorem weighted {S : Finset ι} {f : ι → ℕ} (hp : ∀ i ∈ S, 0 < f i) (w : ι → ℤ) :
    cert (∑ i ∈ S, (w i : ℝ) * log (f i)) (∑ i ∈ S, |(w i : ℝ)| * log (f i)) :=
  sum (fun i hi ↦ power (hp i hi) (w i))

end Erdos677.CutCost
