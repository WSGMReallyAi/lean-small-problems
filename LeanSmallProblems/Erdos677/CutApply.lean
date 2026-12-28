module

public import LeanSmallProblems.Erdos677.CutRoots
public import LeanSmallProblems.Erdos677.CutBlocks

/-!
# 由数值条件直接控制真实区间上的分块数

只需单向整除。幂和检测和方向分离都只使用区间参数及标号的总权重上界。
-/

@[expose] public section
namespace Erdos677.CutApply
open Finset CutSeries CutPacking CutRoots CutBlocks
variable {k m n L r N W : ℕ} {S : Finset ℕ} {u v : ℕ → ℤ}

noncomputable def mass (k W r : ℕ) : ℝ := (W : ℝ) * (k : ℝ) ^ r

noncomputable def cap (k W r : ℕ) : ℝ := 1 + 4 ^ r * mass k W r

noncomputable def tail (m k W r : ℕ) : ℝ := W * (2 * ((k : ℝ) / m) ^ (r + 1))

/-- 只能用到前 N 个正阶。无需知道实际幂和、周期系数或代数方向。 -/
def height (m n k N W : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ N → ∃ e s : ℕ, e.Coprime s ∧ Nat.log 2 k < e ∧ r * e = k * s ∧
    (Nat.lcmUpto k : ℝ) ^ s * (2 * cap k W r) ^ e *
      (((m : ℝ) ^ r * r) * (tail m k W r + tail n k W r) +
        (12 ^ r * (4 * (k : ℝ) / n)) * mass k W r) < 1

theorem weight_bound (hu : bounded k L u) :
    ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ k * (2 * L) := by
  have h : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ ∑ _i ∈ Ioc 0 k, 2 * L := by
    refine sum_le_sum fun i hi ↦ ?_
    have := hu i hi
    rw [abs_le] at this
    omega
  simpa using h

theorem size_bound (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) : size k u ≤ W := by
  simpa [size] using (show ((∑ i ∈ Ioc 0 k, (u i).natAbs : ℕ) : ℝ) ≤ W by exact_mod_cast hw)

theorem moment_bound (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) (r : ℕ) :
    |(moment k u r : ℝ)| ≤ mass k W r := by
  unfold moment
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (size_bound hw)
      (by positivity : 0 ≤ (k : ℝ) ^ r)))
  rw [size, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ (i : ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast (mem_Ioc.mp hi).2) r) (abs_nonneg _)

theorem slope_bound {ξ : ℝ} (hn : 0 < (n : ℝ)) (hk : 2 * (k : ℝ) ≤ n)
    (hx : 1 ≤ ξ) (hy : ξ ≤ 4) (hd : |(m : ℝ) - ξ * n| ≤ 4 * k) (r : ℕ) :
    |((m : ℝ) / n) ^ r - ξ ^ r| ≤ 12 ^ r * (4 * (k : ℝ) / n) := by
  have h : |(m : ℝ) / n - ξ| ≤ 4 * k / n := by
    rw [div_sub' hn.ne', mul_comm (n : ℝ) ξ, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right hd hn.le
  have hx' : |(m : ℝ) / n| ≤ 6 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_trans (le_abs_self _) h, (div_le_iff₀ hn).mpr
      (show 4 * (k : ℝ) ≤ 2 * n by linarith)]
  have ht := CutMoment.lipschitz (by norm_num : (1 : ℝ) ≤ 6) hx'
    (show |ξ| ≤ 6 by rw [abs_le]; constructor <;> linarith) r
  norm_num at ht
  exact ht.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem separation (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (ht : height m n k N W)
    (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) (hw' : ∑ i ∈ Ioc 0 k, (v i).natAbs ≤ W)
    (hr : 0 < r) (hr' : r ≤ N)
    (hu : ∀ j < r, moment k u j = 0) (hv : ∀ j < r, moment k v j = 0)
    (h : moment k u r ≠ 0 ∨ moment k v r ≠ 0) :
    value k u m ≠ value k v n := by
  obtain ⟨a,b,ha,hb,hd',he⟩ := Packets.small_ratio hk hm le_rfl hd
  obtain ⟨ξ,hx,hy,hξ,hΔ⟩ := PeakSlope.direction hk ha hb hd' he
  obtain ⟨e,s,hc,he',ht',hb'⟩ := ht r hr hr'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkn : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have hmass : 0 ≤ mass k W r := by unfold mass; positivity
  have hc' : 1 ≤ cap k W r := by unfold cap; simp [hmass]
  apply separate (hpos.trans_le hnm) hpos hkn hnm hr hu hv h ha hb hd' hc he' hξ ht' hc'
  · exact (moment_bound hw r).trans (le_add_of_nonneg_of_le zero_le_one
      (le_mul_of_one_le_left hmass (one_le_pow₀ (by norm_num))))
  · rw [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ ξ by linarith)]
    exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul
      (pow_le_pow_left₀ (by linarith) hy r) (moment_bound hw' r) (abs_nonneg _) (by positivity))
  have hA : (a : ℝ) ≤ Nat.lcmUpto k := by
    exact_mod_cast hb.le.trans (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd')
  have he₁ : err k u m r ≤ tail m k W r :=
    mul_le_mul_of_nonneg_right (size_bound hw) (by positivity)
  have he₂ : err k v n r ≤ tail n k W r :=
    mul_le_mul_of_nonneg_right (size_bound hw') (by positivity)
  have hdir := slope_bound hpos hkn hx hy hΔ r
  have hcoef := moment_bound hw' r
  refine lt_of_le_of_lt ?_ hb'
  have hcap : 0 < cap k W r := by linarith
  gcongr
  unfold err size
  positivity

/-- 有限高度只允许分离前 N 阶时，乘积相等已经迫使这些阶同时为零。 -/
theorem initial (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (ht : height m n k N W)
    (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) (hw' : ∑ i ∈ Ioc 0 k, (v i).natAbs ≤ W)
    (hu : moment k u 0 = 0) (hv : moment k v 0 = 0)
    (he : value k u m = value k v n) :
    ∀ r ≤ N, moment k u r = 0 ∧ moment k v r = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_cases h : r = 0
    · exact h.symm ▸ And.intro hu hv
    have h₁ (j) (hj : j < r) := (ih j hj (hj.le.trans hr)).1
    have h₂ (j) (hj : j < r) := (ih j hj (hj.le.trans hr)).2
    by_contra! h'
    apply separation hk hm hn hd ht hw hw' (Nat.pos_of_ne_zero h) hr h₁ h₂ _ he
    tauto

/-- 在给定总权重以内，乘积相等且两侧分别零和迫使全部权重为零。 -/
theorem unique (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (hs : enough S k N W) (ht : height m n k N W)
    (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W) (hw' : ∑ i ∈ Ioc 0 k, (v i).natAbs ≤ W)
    (hu : moment k u 0 = 0) (hv : moment k v 0 = 0)
    (he : value k u m = value k v n) :
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0 := by
  have hz := initial hk hm hn hd ht hw hw' hu hv he
  intro i hi
  exact ⟨detect hs hw (fun r hr ↦ (hz r hr).1) i hi,
         detect hs hw' (fun r hr ↦ (hz r hr).2) i hi⟩

theorem rigidity (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (hs : enough S k N (k * (2 * L))) (ht : height m n k N (k * (2 * L))) :
    rigid m n k L :=
  fun _ _ h h' ↦ unique hk hm hn hd hs ht (weight_bound h) (weight_bound h')

/-- 行列联合分块上界。只保留单向整除、有限整数检测条件和数值不等式。 -/
theorem component_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ → Option ι}
    (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (hs : enough S k N (k * (2 * L))) (ht : height m n k N (k * (2 * L)))
    (hp : ∀ j, ∃ i ∈ Ioc 0 k, p i = j)
    (hbal : ∀ j, count k p j = count k q j)
    (hl : limit m n k L (L * crossing m n k p q)) :
    (L + 1) ^ Fintype.card ι ≤ k :=
  components hk (by omega) hn hp hbal hl (rigidity hk hm hn hd hs ht)

end Erdos677.CutApply
