module

public import LeanSmallProblems.Erdos677.Count
public import LeanSmallProblems.Erdos677.Limits

/-!
# 不要求内极限存在的传递

只要在外层滤子上一致趋零，任意非常值内层滤子的上下极限也趋零。
-/

@[expose] public section
namespace Erdos677.Limits
open Filter Topology Finset

variable {α β : Type*} {l : Filter α} {f : α → β → ℝ}

theorem variable_inner (p : α → Filter β) [∀ m, (p m).NeBot] (h : uniform l f) :
    Tendsto (fun m ↦ liminf (f m) (p m)) l (𝓝 0) ∧
    Tendsto (fun m ↦ limsup (f m) (p m)) l (𝓝 0) := by
  have key (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m in l, -ε < liminf (f m) (p m) ∧ liminf (f m) (p m) ≤ limsup (f m) (p m) ∧
        limsup (f m) (p m) < ε := by
    filter_upwards [h (ε / 2) (by positivity)] with m hm
    have hu : ∀ᶠ i in p m, f m i ≤ ε / 2 :=
      Eventually.of_forall fun i ↦ (abs_le.mp (hm i).le).2
    have hd : ∀ᶠ i in p m, -(ε / 2) ≤ f m i :=
      Eventually.of_forall fun i ↦ (abs_le.mp (hm i).le).1
    exact ⟨lt_of_lt_of_le (by linarith : -ε < -(ε / 2))
        (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le (p m) hu) hd),
      liminf_le_limsup (isBoundedUnder_of_eventually_le hu) (isBoundedUnder_of_eventually_ge hd),
      lt_of_le_of_lt (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le (p m) hd) hu)
        (by linarith)⟩
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε hε <;>
    filter_upwards [key ε hε] with m hm <;>
    rw [Real.dist_eq,sub_zero,abs_lt]
  · exact ⟨hm.1,hm.2.1.trans_lt hm.2.2⟩
  · exact ⟨hm.1.trans_le hm.2.1,hm.2.2⟩

theorem ordinary (p : α → Filter β) [∀ m, (p m).NeBot] (h : uniform l f) :
    (∃ g : α → ℝ, Tendsto g l (𝓝 0) ∧ ∀ᶠ m in l, Tendsto (f m) (p m) (𝓝 (g m))) ↔
    ∀ᶠ m in l, liminf (f m) (p m) = limsup (f m) (p m) := by
  constructor
  · rintro ⟨g,_,hg⟩
    filter_upwards [hg] with m hm
    exact hm.liminf_eq.trans hm.limsup_eq.symm
  intro he
  refine ⟨_,(variable_inner p h).1,?_⟩
  filter_upwards [h 1 (by norm_num),he] with m hm hh
  exact tendsto_of_liminf_eq_limsup rfl hh.symm
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun i ↦ (abs_le.mp (hm i).le).2))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun i ↦ (abs_le.mp (hm i).le).1))

theorem cauchy_inner {f : α → ℕ → ℝ} (h : uniform l f)
    (hc : ∀ᶠ m in l, CauchySeq (f m)) :
    ∃ g : α → ℝ, Tendsto g l (𝓝 0) ∧ ∀ᶠ m in l, Tendsto (f m) atTop (𝓝 (g m)) := by
  apply (ordinary (fun _ ↦ atTop) h).mpr
  filter_upwards [hc] with m hm
  obtain ⟨_,hg⟩ := cauchySeq_tendsto_of_complete hm
  exact hg.liminf_eq.trans hg.limsup_eq.symm

theorem oscillation (p : Filter β) [p.NeBot] (h : uniform l f) :
    Tendsto (fun m ↦ liminf (f m) p) l (𝓝 0) ∧
    Tendsto (fun m ↦ limsup (f m) p) l (𝓝 0) := by
  exact variable_inner (fun _ ↦ p) h

/-- 最坏权重可直接选取符号，给出任意变化格集的一致估计的逆命题。 -/
theorem worst {ι : Type*} (S : Finset ι) (a : ι → ℝ) (d : ℝ) :
    (∀ w : ι → ℝ, (∀ i ∈ S, |w i| ≤ 1) → |∑ i ∈ S, w i * a i| ≤ d) ↔
    ∑ i ∈ S, |a i| ≤ d := by
  constructor
  · intro h
    let w (i : ι) : ℝ := if 0 ≤ a i then 1 else -1
    have hw (i) : w i * a i = |a i| := by
      unfold w
      split
      · rename_i hi
        rw [one_mul,abs_of_nonneg hi]
      · rename_i hi
        rw [neg_one_mul,abs_of_neg (lt_of_not_ge hi)]
    have ht := h w (by intro i _; unfold w; split <;> simp)
    simp only [hw] at ht
    exact (le_abs_self _).trans ht
  · intro h w hw
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h)
    intro i hi
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw i hi)

end Erdos677.Limits
