module

public import LeanSmallProblems.TopKVoting.Cycles

/-! # A simultaneous sup-norm realization of biased distances

Use the candidate distance matrix as coordinates. The column indexed
by the candidate being evaluated always attains the sup distance.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Biased
open Paper TwoOmissions Cycles
variable {k n : ℕ} [NeZero n] {σ : Profile k n} {x : Fin n → ℝ}

def site (x : Fin n → ℝ) (a b : Fin n) : ℝ :=
  if a = b then 0 else 2 * max (x a) (x b)

def point (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) (b : Fin n) : ℝ :=
  inversion (σ.report i) x + 2 * suffix (σ.report i) x b

lemma realize (hx : ∀ c, 0 ≤ x c) (i : σ.voters) (a : Fin n) :
    dist (point σ x i) (site x a) = point σ x i a := by
  have h (b : Fin n) : 0 ≤ suffix (σ.report i) x b :=
    le_inf' _ _ fun c _ => hx c
  have h' (b : Fin n) : suffix (σ.report i) x b ≤ x b := suffix_le (Or.inl rfl)
  have hd : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have hp : 0 ≤ point σ x i a := add_nonneg hd (by have := h a; positivity)
  apply le_antisymm
  · apply (dist_pi_le_iff hp).mpr
    intro b
    rw [Real.dist_eq]
    by_cases he : a = b
    · subst b
      simp [site,abs_of_nonneg hp]
    rw [site,ite_eq_right he]
    unfold point
    have ha := suffix_gap (w := a) (x := x) (σ.report i)
    have hb := suffix_gap (w := b) (x := x) (σ.report i)
    rw [abs_le]
    constructor
    · rcases le_total (x a) (x b) with hab|hab
      · rw [max_eq_right hab]; linarith [h a]
      · rw [max_eq_left hab]; linarith [h b]
    · linarith [h a,h' b,le_max_right (x a) (x b)]
  · simpa [Real.dist_eq,site,abs_of_nonneg hp] using dist_le_pi_dist (point σ x i) (site x a) a

lemma consistent_sites (σ : Profile k n) (hx : ∀ c, 0 ≤ x c) :
    Consistent σ.report (point σ x) (site x) := by
  classical
  apply consistent_iff.mpr
  intro i a b hab
  rw [realize hx,realize hx]
  have h : suffix (σ.report i) x a ≤ suffix (σ.report i) x b := by
    apply le_inf'
    intro c hc
    rcases (mem_filter.mp hc).2 with rfl|hbc
    · exact suffix_le (Or.inr hab)
    exact suffix_le (Or.inr ((lt_rank i).mp (((lt_rank i).mpr hab).trans ((lt_rank i).mpr hbc))))
  unfold point
  linarith

lemma attained (hx : ∀ c, 0 ≤ x c) (hz : ∃ c, x c = 0) (w : Fin n) :
    ratio (avg (point σ x) (site x w)) (best (point σ x) (site x)) = value σ x w := by
  classical
  let d := ∑ i, inversion (σ.report i) x
  have hp : 0 < (Fintype.card σ.voters : ℝ) := by positivity
  have h (a) : cost (point σ x) (site x a) = ∑ i, point σ x i a :=
    sum_congr rfl fun i _ => realize hx i a
  have he : best (point σ x) (site x) = d / Fintype.card σ.voters := by
    obtain ⟨c,hc⟩ := hz
    apply le_antisymm
    · apply (inf'_le _ (mem_univ c)).trans
      rw [avg,h]
      apply div_le_div_of_nonneg_right _ hp.le
      apply sum_le_sum
      intro i _
      have hs : suffix (σ.report i) x c ≤ x c := suffix_le (Or.inl rfl)
      unfold point
      linarith
    · apply le_inf'
      intro a _
      rw [avg,h]
      apply div_le_div_of_nonneg_right _ hp.le
      apply sum_le_sum
      intro i _
      have hs : 0 ≤ suffix (σ.report i) x a := le_inf' _ _ fun j _ => hx j
      unfold point
      linarith
  rw [he,avg,h]
  simp only [value,point,d,ratio,div_eq_zero_iff,hp.ne',or_false,div_div_div_cancel_right₀ hp.ne']

theorem pointwise (σ : Profile k n) (w : Fin n) : worst σ w = distortion σ w := by
  apply le_antisymm
  · unfold worst
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun hz => ?_
    rw [← attained hx hz]
    unfold distortion
    exact le_iSup_of_le (Fin n → ℝ) (le_iSup_of_le inferInstance
      (le_iSup_of_le (point σ x) (le_iSup_of_le (site x)
        (le_iSup_of_le (consistent_sites σ hx) le_rfl))))
  by_cases he : worst σ w = ⊤
  · rw [he]; exact le_top
  have one : (1 : ℝ≥0∞) ≤ worst σ w := by
    unfold worst
    apply le_iSup_of_le (fun _ => 0)
    apply le_iSup_of_le (fun _ => le_rfl)
    apply le_iSup_of_le (show ∃ _ : Fin n, (0 : ℝ) = 0 from ⟨0,rfl⟩)
    simp [value,inversion,suffix,ratio]
    split <;> simp
  have hd : 1 ≤ (worst σ w).toReal := by
    simpa using ENNReal.toReal_mono he one
  have hb : worst σ w ≤ ENNReal.ofReal (worst σ w).toReal :=
    (ENNReal.ofReal_toReal he).ge
  apply le_trans _ (ENNReal.ofReal_toReal he).le
  unfold distortion
  simp only [iSup_le_iff]
  intro Y inst v u hc
  exact (placement_le v u w hd).mpr (transfer hd σ w hb v u hc)

theorem global_eq : W k n = Paper.W k n := by
  simp only [W,Paper.minimax,pointwise]

end TopKVoting.Biased
