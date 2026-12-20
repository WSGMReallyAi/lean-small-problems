module

public import LeanSmallProblems.TopKVoting.Uniform
public import LeanSmallProblems.TopKVoting.Image

/-! # Removing electorate size and voter weights from deterministic guarantees -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Stride
open Paper Biased Ballots

variable {k n : ℕ} [NeZero n] {D : ℝ}

/-- Only a finite matrix of radii is specified. Each row chooses its own zero. -/
def Dual (k n : ℕ) [NeZero n] (D : ℝ) :=
  ∀ x : Fin n → Fin n → ℝ, (∀ w a, 0 ≤ x w a) → (∀ w, ∃ b, x w b = 0) →
    ∃ p, Blocker (fun (b : Report k n) w =>
      suffix b (x w) w - ((D - 1) / 2) * inversion b (x w)) p

def Weighted (k n : ℕ) (D : ℝ) :=
  ∀ (V : Type) [Fintype V] (r : V → Report k n) (m : V → ℝ), (∀ i, 0 ≤ m i) →
    ∃ w : Fin n, ∀ (Y : Type) [PseudoMetricSpace Y] (v : V → Y) (u : Fin n → Y),
      Consistent r v u → ∀ o,
        ∑ i, m i * dist (v i) (u w) ≤ D * ∑ i, m i * dist (v i) (u o)

theorem dual (hd : 1 ≤ D) (bound : Paper.W k n ≤ ENNReal.ofReal D) : Dual k n D := by
  intro x hx hz
  by_contra no
  obtain ⟨σ,hσ⟩ := Ballots.alternative.mpr no
  rw [Paper.minimax] at bound
  obtain ⟨w,_,hw⟩ := exists_min_image univ (distortion σ) univ_nonempty
  have hs : distortion σ w ≤ ENNReal.ofReal D :=
    (le_iInf fun a => hw a (mem_univ _)).trans (iSup_le_iff.mp bound σ)
  let l := (D - 1) / 2
  have hl : 0 ≤ l := by unfold l; linarith
  rw [show D = 1 + 2 * l by unfold l; ring, Flow.winner hl] at hs
  obtain ⟨b,hb⟩ := hz w
  have hm := (Joint.test hl (hx w)).mp ((Flow.single hl).mpr (hs b) _ (hx w) hb)
  unfold Joint.margin TwoOmissions.share at hm
  exact hm.not_gt (div_pos (hσ w) (by positivity))

theorem weighted_tests (dual : Dual k n D) {V : Type} [Fintype V]
    (r : V → Report k n) (m : V → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ w, ∀ x : Fin n → ℝ, (∀ a, 0 ≤ x a) → (∃ b, x b = 0) →
      ∑ i, m i * (suffix (r i) x w - ((D - 1) / 2) * inversion (r i) x) ≤ 0 := by
  classical
  by_contra fail
  push Not at fail
  choose x hx hz pos using fail
  obtain ⟨p,hp,hs,hb⟩ := dual x hx hz
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! no
    linarith [sum_nonpos (s := univ) fun i _ => no i]
  have he : 0 < ∑ w, p w * ∑ i, m i * (suffix (r i) (x w) w -
      ((D - 1) / 2) * inversion (r i) (x w)) :=
    sum_pos' (fun w _ => mul_nonneg (hp w) (pos w).le) ⟨j,mem_univ j,mul_pos hj (pos j)⟩
  simp_rw [mul_sum] at he
  rw [sum_comm] at he
  apply he.not_ge
  apply sum_nonpos
  intro i _
  have h := mul_nonpos_of_nonneg_of_nonpos (hm i) (hb (r i))
  rw [mul_sum] at h
  exact le_trans (sum_le_sum fun w _ => le_of_eq (mul_left_comm _ _ _)) h

theorem weighted (hd : 1 ≤ D) (d : Dual k n D) : Weighted k n D := by
  classical
  intro V _ r m hm
  obtain ⟨w,hw⟩ := weighted_tests d r m hm
  refine ⟨w,?_⟩
  intro Y _ v u hc o
  let x := fun c => dist (u c) (u o)
  have hx : ∀ c, 0 ≤ x c := fun _ => dist_nonneg
  have h := hw x hx ⟨o,dist_self _⟩
  have ha := consistent_iff.mp hc
  have h₁ (i : V) : inversion (r i) x ≤ 2 * dist (v i) (u o) := by
    apply max_le (by positivity)
    apply sup'_le
    rintro ⟨c, d⟩ _
    change (if Above (r i) c d then x c - x d else 0) ≤ _
    split
    next he =>
      unfold x
      linarith only [ha i c d he, dist_triangle_left (u c) (u o) (v i),
        dist_triangle (v i) (u o) (u d), dist_comm (u o) (u d)]
    next => positivity
  have h₂ (i : V) :
      dist (v i) (u w) - dist (v i) (u o) ≤ suffix (r i) x w := by
    apply le_inf'
    intro c hmem
    have he : dist (v i) (u w) ≤ dist (v i) (u c) := by
      rcases (mem_filter.mp hmem).2 with rfl | h
      · exact le_rfl
      · exact ha i w c h
    unfold x
    linarith only [he, dist_triangle (v i) (u o) (u c), dist_comm (u o) (u c)]
  rw [mul_sum,← sub_nonpos,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) h
  intro i _
  have row : dist (v i) (u w) - D * dist (v i) (u o) ≤
      suffix (r i) x w - ((D - 1) / 2) * inversion (r i) x := by
    linarith only [h₂ i,mul_le_mul_of_nonneg_left (h₁ i) (sub_nonneg.mpr hd)]
  linarith only [mul_le_mul_of_nonneg_left row (hm i)]

theorem unweight (hd : 1 ≤ D) (h : Weighted k n D) :
    Paper.W k n ≤ ENNReal.ofReal D := by
  apply (Paper.guarantee_iff hd).mp
  intro V inst ne r
  obtain ⟨w,hw⟩ := h V r (fun _ => 1) (fun _ => zero_le_one)
  exact ⟨w,fun Y _ v u hc o => by simpa [cost] using hw Y v u hc o⟩

theorem weighted_iff (hd : 1 ≤ D) :
    Weighted k n D ↔ Paper.W k n ≤ ENNReal.ofReal D :=
  ⟨unweight hd,fun h => weighted hd (dual hd h)⟩

theorem dual_iff (hd : 1 ≤ D) :
    Dual k n D ↔ Paper.W k n ≤ ENNReal.ofReal D :=
  ⟨fun h => unweight hd (weighted hd h),dual hd⟩

theorem weighted_uniform (hk : k + 2 = n) (hn : 5 ≤ n) :
    Weighted k n (92 / 25) :=
  (weighted_iff (by norm_num)).mpr (upper hk hn)

end TopKVoting.Stride
