module

public import LeanSmallProblems.Erdos677.Profile

/-!
# 两个极限参数的分离

用于证明的阶数与观测的指标可以独立。每一固定阶的估计从某处起
对所有观测一致成立，即可沿任意路径传递，也可先取观测的极限。
-/

@[expose] public section
namespace Erdos677.Limits
open Finset Filter Topology

/-- 任意格集上的一致估计，控制任意有界的实权。 -/
theorem weighted {ι : Type*} {S : Finset ι} {a w : ι → ℝ} {d : ℝ}
    (h : ∀ T ⊆ S, |∑ i ∈ T, a i| ≤ d) (hw : ∀ i ∈ S, |w i| ≤ 1) :
    |∑ i ∈ S, w i * a i| ≤ 2 * d := by
  have hp := (abs_le.mp (h (S.filter fun i ↦ 0 ≤ a i) (filter_subset _ _))).2
  have hn := (abs_le.mp (h (S.filter fun i ↦ ¬ 0 ≤ a i) (filter_subset _ _))).1
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ S, |a i| := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw i hi)
    _ ≤ 2 * d := by
      rw [← sum_filter_add_sum_filter_not S (fun i ↦ 0 ≤ a i)]
      have e₁ : (∑ i ∈ S with 0 ≤ a i, |a i|) = ∑ i ∈ S with 0 ≤ a i, a i :=
        sum_congr rfl fun _ hi ↦ abs_of_nonneg (mem_filter.mp hi).2
      have e₂ : (∑ i ∈ S with ¬ 0 ≤ a i, |a i|) = ∑ i ∈ S with ¬ 0 ≤ a i, -a i :=
        sum_congr rfl fun _ hi ↦ abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
      rw [e₁,e₂,sum_neg_distrib]
      linarith

variable {α β : Type*} {l : Filter α} {f : α → β → ℝ}

def uniform (l : Filter α) (f : α → β → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, ∀ h, |f m h| < ε

/-- 内部阶数可以取任意固定正整数，起始门槛不必一致。 -/
theorem envelope {height : α → ℝ} (ht : Tendsto height l atTop)
    (he : ∀ s : ℕ, 0 < s → ∃ C : ℝ, ∀ᶠ m in l, ∀ h,
      |f m h| ≤ 1 / (s : ℝ) + C / height m) : uniform l f := by
  intro ε hε
  have hu := (tendsto_order.mp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).2
    (ε/2) (by positivity)
  obtain ⟨s,hs,hp⟩ := (hu.and (eventually_gt_atTop 0)).exists
  obtain ⟨C,hC⟩ := he s hp
  filter_upwards [hC,(tendsto_order.mp (ht.const_div_atTop C)).2 (ε/2) (by positivity)]
    with m hm hh h
  exact (hm h).trans_lt (by linarith)

theorem path {γ : Type*} {p : Filter γ} (he : uniform l f)
    {m : γ → α} (hm : Tendsto m p l) (h : γ → β) :
    Tendsto (fun i ↦ f (m i) (h i)) p (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm.eventually (he ε hε)] with i hi
  simpa only [Real.dist_eq,sub_zero] using hi (h i)

/-- 每个固定起点有内极限时，可先取内极限。 -/
theorem reverse {p : Filter β} [p.NeBot] {g : α → ℝ} (he : uniform l f)
    (hg : ∀ᶠ m in l, Tendsto (f m) p (𝓝 (g m))) : Tendsto g l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he (ε/2) (by positivity),hg] with m hm hh
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (le_of_tendsto hh.abs (Eventually.of_forall fun h ↦ (hm h).le))
    (by linarith)

end Erdos677.Limits
