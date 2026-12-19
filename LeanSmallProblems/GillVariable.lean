module

public import LeanSmallProblems.GillVariableLower
public import LeanSmallProblems.GillMix
public import LeanSmallProblems.GillDeviation

/-!
# Uniform bounds for two equal runs with a varying gap

The constants are chosen before the length, gap and alphabet.
The upper bound combines the two-state test with a local modular test.
-/

@[expose] public section
noncomputable section
namespace Gill.Variable
open Real Filter List
variable {A : Type} {a b : A} {n k B : ℕ} {w δ δ₀ γ u : ℝ}

theorem combine (ab : a ≠ b) (hn : 0 < n) (hd : 0 ≤ δ)
    (hw : 0 < w) (hw' : w < 1) (near : δ < (1 - w) * γ)
    (far : 2048 * (n * sqrt δ) ^ 2 < w * (B : ℝ) ^ 2)
    (localTest : Modular.LocalTest k a b n B γ) :
    Can (2 + k) (replicate n a ++ replicate n b) δ := by
  obtain ⟨M,best,loss⟩ := SmallGap.deviation ab hn
  obtain ⟨N,full,test⟩ := localTest
  refine ⟨M.mix N hw.le hw'.le, ?_⟩
  intro v len ne
  simp only [length_append, length_replicate] at len
  rw [PFA.mix_score, PFA.mix_score, full]
  rcases test v len ne with h | ⟨i,j,rfl,off⟩
  · linarith [mul_le_mul_of_nonneg_left (best v len ne) hw.le,
      mul_lt_mul_of_pos_left h (sub_pos.mpr hw')]
  · simp only [length_append, length_replicate] at len
    have lose := mul_le_mul_of_nonneg_left (loss i j B len off) hw.le
    rw [mul_pow, sq_sqrt hd] at far
    have split : δ < w * (M.score (replicate n a ++ replicate n b) -
        M.score (replicate i a ++ replicate j b)) := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2048 * (n : ℝ) ^ 2)
      linarith
    linarith [mul_le_mul_of_nonneg_left (N.score_le (replicate i a ++ replicate j b))
      (sub_nonneg.mpr hw'.le)]

/-- Rounding a single multiple of e+u simultaneously meets the threshold for
the prime count, the gap requirement and the comparison of both logarithms. -/
private theorem radius (N : ℕ) (hw : 0 < w) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u → ∃ B : ℕ,
      N ≤ B ∧ 2048 * u^2 < w * (B : ℝ)^2 ∧
      log (log (exp (exp 1) + u)) ≤ log (log B) ∧
      log B ^ 2 ≤ D * log (exp 1 + u) ^ 2 := by
  let K := (N : ℝ) + exp (exp 1) + 2048 / w + 1
  have pK : 1 ≤ K := by unfold K; linarith [exp_pos (exp 1), show 0 < 2048 / w by positivity]
  have lK : 0 ≤ log (K + 1) := log_nonneg (by linarith)
  refine ⟨(log (K + 1) + 1)^2, by positivity, ?_⟩
  intro u hu
  let x := exp 1 + u
  have ex : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have px : 1 ≤ x := by unfold x; linarith
  have xu : u < x := by unfold x; linarith
  have xl : 1 ≤ log x := (logs hu).1
  let B := ⌈K * x⌉₊
  have lo : K * x ≤ B := Nat.le_ceil _
  have kB : K ≤ B := (le_mul_of_one_le_right (by linarith : 0 ≤ K) px).trans lo
  have scaled : (N : ℝ) + exp (exp 1) + 2048 / w + 1 + u ≤ B := by
    have t := mul_le_mul_of_nonneg_right pK hu
    have r := le_mul_of_one_le_right (show 0 ≤ K by linarith) ex
    change K + u ≤ _
    unfold x at lo
    linarith
  have divp : 0 < 2048 / w := by positivity
  have ub : u < B := by linarith [exp_pos (exp 1)]
  have pb : 0 < (B : ℝ) := hu.trans_lt ub
  have big : exp (exp 1) + u ≤ B := by linarith
  have b1 : 1 ≤ (B : ℝ) := pK.trans kB
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (N : ℝ) ≤ B by linarith [exp_pos (exp 1)])
  · have l : 2048 / w * u < B := by
      have short : 2048 / w ≤ K := by unfold K; linarith [exp_pos (exp 1)]
      exact (mul_lt_mul_of_pos_left xu divp).trans_le
        ((mul_le_mul_of_nonneg_right short (by linarith : 0 ≤ x)).trans lo)
    have z : 2048 * u < B * w := (div_lt_iff₀ hw).mp (by rwa [div_mul_eq_mul_div] at l)
    linarith [mul_lt_mul_of_pos_right z pb, mul_le_mul_of_nonneg_left ub.le
      (show 0 ≤ 2048 * u by positivity)]
  · have a1 := log_le_log (by positivity) big
    have p := log_le_log (exp_pos (exp 1)) (le_add_of_nonneg_right hu)
    rw [log_exp] at p
    exact log_le_log ((exp_pos 1).trans_le p) a1
  · have h : (B : ℝ) ≤ (K + 1) * x := by
      have := Nat.ceil_lt_add_one (show 0 ≤ K * x from (by
        exact mul_nonneg (by linarith) (by linarith)))
      change (↑⌈K * x⌉₊ : ℝ) ≤ _
      linarith
    have logB := log_le_log pb h
    rw [log_mul (by linarith) (by linarith)] at logB
    rw [← mul_pow]
    apply pow_le_pow_left₀ (log_nonneg b1)
    change log B ≤ _ * log x
    linarith [le_mul_of_one_le_right lK xl]

theorem upper (hd₀ : 0 < δ₀) (hu₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Type} {a b : A}, a ≠ b → ∀ (n : ℕ), 0 < n →
      ∀ δ : ℝ, 0 ≤ δ → ∀ hd : δ ≤ δ₀,
        (states (replicate n a ++ replicate n b) δ (hd.trans_lt hu₀) : ℝ) ≤
          C * shape (n * sqrt δ) := by
  let w := (1 - δ₀) / 2
  have hw : 0 < w := by unfold w; linarith
  have hw' : w < 1 := by unfold w; linarith
  have le : δ₀ / (1 - w) < 1 := (div_lt_iff₀ (by linarith)).mpr (by unfold w; linarith)
  obtain ⟨γ,hg,hu⟩ := exists_between le
  obtain ⟨C,hc,h⟩ := Growth.local_uniform hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨D,pD,size⟩ := radius N hw
  refine ⟨3 * C * D, by positivity, ?_⟩
  intro A a b ab n hn δ pd hd
  let u := n * sqrt δ
  have pu : 0 ≤ u := by unfold u; positivity
  obtain ⟨B,nb,far,low,high⟩ := size u pu
  obtain ⟨k,loc,cost⟩ := hN B nb ab n hn
  have near : δ < (1 - w) * γ := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hw')).mp hg]
  have can := combine ab hn pd hw hw' near far loc
  have kp : 0 < k := by
    obtain ⟨M,_⟩ := loc
    by_contra! h
    have e : k = 0 := by omega
    subst k
    simpa using M.total
  have le' : (states (replicate n a ++ replicate n b) δ (hd.trans_lt hu₀) : ℝ)
      ≤ 3 * (k : ℝ) := by
    exact_mod_cast (states_le (hd.trans_lt hu₀) can).trans (show 2 + k ≤ 3 * k by omega)
  apply le'.trans
  change 3 * (k : ℝ) ≤ 3 * C * D * shape u
  have denom := (logs pu).2
  unfold shape
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < log (log (exp (exp 1) + u)))]
  linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left high hc.le]

/-- A single pair of constants works simultaneously for every alphabet,
positive run length and gap up to the fixed ceiling. -/
theorem two_runs_uniform (hd₀ : 0 < δ₀) (hu₀ : δ₀ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {A : Type} {a b : A}, a ≠ b → ∀ (n : ℕ), 0 < n →
      ∀ δ : ℝ, 0 ≤ δ → ∀ hd : δ ≤ δ₀,
        let m := (states (replicate n a ++ replicate n b) δ (hd.trans_lt hu₀) : ℝ)
        let u := (n : ℝ) * sqrt δ
        c * shape u ≤ m ∧ m ≤ C * shape u := by
  obtain ⟨D,hd,hL⟩ := lower
  obtain ⟨C,hc,hU⟩ := upper hd₀ hu₀
  refine ⟨D⁻¹, C, by positivity, hc, ?_⟩
  intro A a b ab n hn δ hδ le
  dsimp only
  exact ⟨(inv_mul_le_iff₀ hd).mpr (hL ab n δ hδ (le.trans_lt hu₀)),
    hU ab n hn δ hδ le⟩

/-- Bounded state complexity along a family is equivalent to bounded n²δ.
There is no monotonicity or growth hypothesis on the run lengths. -/
theorem bounded_iff {ι : Type} (ab : a ≠ b) (hd₀ : 0 < δ₀) (hu₀ : δ₀ < 1)
    (n : ι → ℕ) (δ : ι → ℝ) (hn : ∀ i, 0 < n i)
    (hd : ∀ i, 0 ≤ δ i) (hu : ∀ i, δ i ≤ δ₀) :
    (∃ K : ℕ, ∀ i, states (replicate (n i) a ++ replicate (n i) b)
      (δ i) ((hu i).trans_lt hu₀) ≤ K) ↔
    (∃ R : ℝ, ∀ i, (n i : ℝ) ^ 2 * δ i ≤ R) := by
  constructor
  · rintro ⟨K,hK⟩
    let m := 2 * K + 1
    let D := exp (7 + (m : ℝ) * log m)
    refine ⟨(100000 * (K : ℝ) ^ 7 * D) ^ 2, fun i => ?_⟩
    obtain ⟨L,sz,hp,le⟩ := Power.boundary ab (hd i) ((hu i).trans_lt hu₀)
      (states_exact (replicate (n i) a ++ replicate (n i) b) ((hu i).trans_lt hu₀)).1
    have ki := hK i
    have h := Growth.lcm_cutoff L 1 zero_le_one m (by unfold m; omega)
      (by unfold m; omega) hp
    have dd : (L.lcm : ℝ) ≤ D := (log_le_iff_le_exp (by positivity)).mp (by linarith)
    have step : n i * sqrt (δ i) ≤ 100000 * (K : ℝ) ^ 7 * D := by
      apply le.trans
      gcongr
    have sq := pow_le_pow_left₀ (by positivity) step 2
    rwa [mul_pow, sq_sqrt (hd i)] at sq
  · rintro ⟨R,hR⟩
    obtain ⟨C,hc,h⟩ := upper hd₀ hu₀
    refine ⟨⌈C * log (exp 1 + sqrt R) ^ 2⌉₊, fun i => ?_⟩
    let u := n i * sqrt (δ i)
    have lu : u ≤ sqrt R := Real.le_sqrt_of_sq_le (by
      unfold u
      rw [mul_pow, sq_sqrt (hd i)]
      exact hR i)
    obtain ⟨p,q⟩ := logs (show 0 ≤ u by unfold u; positivity)
    have mono := log_le_log (by positivity) (add_le_add_right lu (exp 1))
    have small : shape u ≤ log (exp 1 + sqrt R) ^ 2 :=
      (div_le_self (sq_nonneg _) q).trans (pow_le_pow_left₀ (by linarith) mono _)
    exact_mod_cast ((h ab (n i) (hn i) (δ i) (hd i) (hu i)).trans
      (mul_le_mul_of_nonneg_left small hc.le)).trans (Nat.le_ceil _)

end Gill.Variable
