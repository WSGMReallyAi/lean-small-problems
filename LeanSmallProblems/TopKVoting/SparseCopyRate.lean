module

public import LeanSmallProblems.TopKVoting.SparseReplication

/-! # A direct finite inequality for the original omission envelope -/

@[expose] public section
noncomputable section
open Filter Topology
namespace TopKVoting.SparseCopyRate
open SparseDual SparseMatrix ReportFraction

def gap (y : ℝ) := (3 - F (1-y)) / y

lemma arithmetic {y v C t : ℝ} (hy : 0 < y) (hv : y < v)
    (hc : 0 ≤ C) (ht : v - y ≤ y * t)
    (h : 1 + 2 * ((t ^ 2 - C) / (t * (t + C))) ≤ F (1 - y)) :
    gap y ≤ 2*C*v/(v-y)^2 := by
  have hp : 0 < v-y := sub_pos.mpr hv
  have ht' : 0 < t := pos_of_mul_pos_right (hp.trans_le ht) hy.le
  have he : (3 - (1+2*((t^2-C)/(t*(t+C))))) / y =
      2*C*(1+1/t) / (y*(t+C)) := by field_simp; ring
  have hv' : 1+1/t ≤ v/(v-y) := by
    rw [le_div_iff₀ hp,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith only [(div_le_iff₀ ht').mpr ht]
  have hden : v-y ≤ y*(t+C) := ht.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) hy.le)
  unfold gap
  refine (div_le_div_of_nonneg_right (sub_le_sub_left h _) hy.le).trans ?_
  rw [he]
  calc
    _ ≤ 2*C*(v/(v-y)) / (v-y) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by positivity))
        (by positivity)).trans (div_le_div_of_nonneg_left (by have := hy.trans hv; positivity)
          hp hden)
    _ = _ := by field_simp [hp.ne']

variable {V : Type} [Fintype V] {k n : ℕ} [NeZero n] {E : Election V k n}
  {Y : Table n} {y : ℝ}

theorem bound (hk : 0 < k) (hkn : k ≤ n) (hY : Y ∈ domain E)
    (hy : 0 < y) (hv : y < (k : ℝ) / n) :
    gap y ≤ 2 * (price E Y - 1) * ((k : ℝ) / n) / ((k : ℝ) / n - y)^2 := by
  let v := (k : ℝ) / n
  let N := ⌊v/y⌋₊
  have hn : 1 ≤ N :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div hy).mpr hv.le)
  have he : y * N ≤ v := (mul_comm y (N:ℝ)).le.trans
    ((le_div_iff₀ hy).mp (Nat.floor_le (by unfold v; positivity)))
  have hl : v-y ≤ y * N := by linarith only [(div_lt_iff₀ hy).mp (Nat.lt_floor_add_one (v/y))]
  exact arithmetic hy hv (sub_nonneg.mpr (SparseMatrix.floor E hk hY)) hl
    (SparseReplication.envelope hk hkn hY hn he)

theorem eventually (hk : 0 < k) (hkn : k ≤ n) (hY : Y ∈ domain E)
    {c : ℝ} (hc : 2 * (price E Y - 1) / ((k : ℝ) / n) < c) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, gap y < c := by
  let v := (k : ℝ) / n
  have hv : 0 < v :=
     div_pos (by exact_mod_cast hk) (by exact_mod_cast (NeZero.pos n))
  let f : ℝ → ℝ := fun t => 2 * (price E Y - 1) * v / (v - t)^2
  have he : f 0 = 2 * (price E Y - 1) / v := by unfold f; rw [sub_zero]; field_simp
  have hcont : ContinuousAt f 0 := by
    unfold f; fun_prop (disch := simp [hv.ne'])
  have ht := hcont.continuousWithinAt (s := Set.Ioi 0)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hv),
    ht.tendsto.eventually (gt_mem_nhds (he.trans_lt hc))] with y hy hy' h
  exact (bound hk hkn hY hy hy').trans_lt h

end TopKVoting.SparseCopyRate
