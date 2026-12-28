module

public import LeanSmallProblems.Erdos677.CutRatio

/-!
# 乘积相等时恢复总指数和前缀幂和

只已知两侧总指数相同。用整表比值的对数间隙，先证明这个共同整数必须为零。
-/

@[expose] public section
namespace Erdos677.JointInitial
open Finset Real CutPacking CutSeries CutRatio CutApply

variable {m n k W N : ℕ} {f g : ℕ → ℤ}

def mass (k : ℕ) (f : ℕ → ℤ) : ℕ := ∑ i ∈ Ioc 0 k, (f i).natAbs

def small (m n k W : ℕ) : Prop :=
  tail m k (2 * k * W) 0 + tail n k (2 * k * W) 0 < 1 / (Nat.lcmUpto k : ℝ)

theorem centered (hw : mass k f ≤ W) :
    mass k (adjust k f (total k f)) ≤ 2 * k * W := by
  have ht : (total k f).natAbs ≤ W := (Int.natAbs_sum_le _ _).trans hw
  have ha : mass k (adjust k f (total k f)) ≤
      ∑ i ∈ Ioc 0 k, (k * (f i).natAbs + W) := by
    apply sum_le_sum
    intro i _
    exact (Int.natAbs_sub_le _ _).trans
      (add_le_add (by rw [Int.natAbs_mul, Int.natAbs_natCast]) ht)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul] at ha
  calc
    _ ≤ k * mass k f + k * W := ha
    _ ≤ k * W + k * W := by gcongr
    _ = _ := by ring

theorem total_zero (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hl : small m n k W)
    (hw : mass k f ≤ W) (hw' : mass k g ≤ W)
    (hb : total k f = total k g) (he : value k f m = value k g n) : total k f = 0 := by
  obtain ⟨a,b,ha,hb',hd',he'⟩ := Packets.small_ratio hk hm le_rfl hd
  have hT : full m n k = (b : ℚ) / a := by
    have hpos := pos n k (fun _ ↦ 1)
    rw [ones] at hpos
    rw [full, ratio, ones, ones, div_eq_div_iff hpos.ne' (by positivity), mul_comm (b : ℚ)]
    exact_mod_cast he'
  have hlow : 1 / (Nat.lcmUpto k : ℝ) ≤ log (full m n k : ℝ) := by
    rw [hT]
    exact CutDependence.lower ha hb' hd'
  have hg := centered hw'
  rw [← hb] at hg
  have hx := (CutRatio.upper hk hm hn (centered hw) hg (adjust_zero rfl)
    (adjust_zero hb.symm)).trans_lt hl
  rw [← CutRatio.read, log_ratio, he, sub_self, mul_zero, zero_sub, abs_neg, abs_mul] at hx
  by_contra hh
  exact hx.not_ge (hlow.trans ((le_abs_self _).trans
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hh))))

/-- 从总指数相同的任意短关系推出两侧各自的零阶至 N 阶全为零。 -/
theorem initial (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hl : small m n k W)
    (ht : height m n k N W) (hw : mass k f ≤ W) (hw' : mass k g ≤ W)
    (hb : total k f = total k g) (he : value k f m = value k g n) :
    ∀ r ≤ N, moment k f r = 0 ∧ moment k g r = 0 := by
  have hz := total_zero hk hm hn hd hl hw hw' hb he
  exact CutApply.initial hk hm hn hd ht hw hw' (by simpa [moment,total] using hz)
    (by simpa [moment,total] using (hb.symm.trans hz)) he

end Erdos677.JointInitial
