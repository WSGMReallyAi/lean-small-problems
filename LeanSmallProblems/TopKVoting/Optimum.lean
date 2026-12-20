module

public import LeanSmallProblems.TopKVoting.Second
public import LeanSmallProblems.TopKVoting.All

/-! # Existence and exact strict cut of the optimal randomized constant -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Mixed
open Paper Decision Variable

variable {n k : ℕ} [NeZero n] {D E : ℝ}

def optimal (k n : ℕ) [NeZero n] := sInf {D : ℝ | 1 ≤ D ∧ feasible k n D}

theorem pure (hd : 1 ≤ D) (h : Paper.W k n ≤ ENNReal.ofReal D) : feasible k n D := by
  intro σ
  obtain ⟨w,hw⟩ := (Paper.guarantee_iff hd).mpr h _ σ.report
  refine ⟨fun a => if w = a then 1 else 0,⟨fun a => ?_,?_⟩,?_⟩
  · simp only; split <;> norm_num
  · simp
  intro Y _ v u hc o
  have hh := hw Y v u (consistent_iff.mpr hc) o
  simpa [cost,placement] using hh

theorem monotone (h : feasible k n D) (he : D ≤ E) : feasible k n E := by
  intro σ
  obtain ⟨p,hp,hh⟩ := h σ
  refine ⟨p,hp,?_⟩
  intro Y _ v u hv o
  apply (hh Y v u hv o).trans
  exact mul_le_mul_of_nonneg_right he
    (sum_nonneg fun i _ => mul_nonneg zero_le_one dist_nonneg)

theorem open_failure (k n : ℕ) [NeZero n] : IsOpen {D : ℝ | Rectangle k n D} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro d ⟨t,ht,z,hz,s,hs,u,hu,h⟩
  let f (a : Fin n) (e : ℝ) := ∑ b ∈ s, u b * blend e t z b a
  refine ⟨⋂ a, {e | 0 < f a e},fun e he =>
    ⟨t,ht,z,hz,s,hs,u,hu,fun a => Set.mem_iInter.mp he a⟩,?_,Set.mem_iInter.mpr h⟩
  apply isOpen_iInter_of_finite
  intro a
  apply isOpen_lt continuous_const
  unfold f blend test
  fun_prop

theorem attained (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsLeast {D : ℝ | 1 ≤ D ∧ feasible k n D} (optimal k n) := by
  have hne : {D : ℝ | 1 ≤ D ∧ feasible k n D}.Nonempty := by
    have hl : 1 ≤ 1 + 2 * Arbitrary.rate n (n-k) := by
      have h : Arbitrary.rho ≤ Arbitrary.rate n (n-k) := le_max_left _ _
      linarith [Arbitrary.root.1]
    exact ⟨_,hl,pure hl (Arbitrary.upper hk (by omega))⟩
  have hb : BddBelow {D : ℝ | 1 ≤ D ∧ feasible k n D} := ⟨1, fun _ h => h.1⟩
  have hc : IsClosed {D : ℝ | 1 ≤ D ∧ feasible k n D} := by
    have eq : {D : ℝ | 1 ≤ D ∧ feasible k n D} =
        Set.Ici 1 ∩ {D : ℝ | Rectangle k n D}ᶜ := by
      ext D
      apply and_congr_right
      intro hd
      change feasible k n D ↔ ¬ Rectangle k n D
      rw [← exact_test hd,not_not]
    rw [eq]
    exact isClosed_Ici.inter (open_failure k n).isClosed_compl
  exact ⟨hc.csInf_mem hne hb,fun _ h => csInf_le hb h⟩

theorem strict_cut (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ D) :
    D < optimal k n ↔ Rectangle k n D := by
  rw [← exact_test hd]
  have h := attained hk hkn
  exact ⟨fun ht hf => ht.not_ge (h.2 ⟨hd,hf⟩),
    fun hf => lt_of_not_ge fun he => hf (monotone h.1.2 he)⟩

theorem best_rule (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ rule : Profile k n → Fin n → ℝ, ∀ σ, rule σ ∈ simplex (Fin n) ∧
      Safe (d := fun _ => k) σ.report (fun _ => 1) (optimal k n) (rule σ) := by
  exact Classical.axiomOfChoice (attained hk hkn).1.2

theorem more_information (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    optimal k n ≤ 1 + 2 / Second.target n ∧
    1 + 2 / Second.target n < 3 - 2 / (n:ℝ) := by
  have := Second.target_pos hn
  exact ⟨(attained (by omega : 1 ≤ k) hkn).2
    ⟨le_add_of_nonneg_right (by positivity),Second.upper hn hk⟩,Second.improvement hn⟩

/-- Even when at least two candidates compete, the omitted fraction alone
cannot determine the deterministic optimum. -/
theorem no_fraction :
    ¬ ∃ F : ℝ → ENNReal, ∀ (n m : ℕ) [NeZero n], 2 ≤ n → m < n →
      Paper.W (n-m) n = F ((m:ℝ)/n) := by
  rintro ⟨F,h⟩
  have h2 := h 2 1 (by decide) (by decide)
  have h4 := h 4 2 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,Nat.reduceSub] at h2 h4
  rw [Arbitrary.complete_exact (m := 1) (by decide) rfl le_rfl] at h2
  rw [AllSizes.exact_four.2.2] at h4
  have he := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity)).mp (h2.trans h4.symm)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end TopKVoting.Mixed
