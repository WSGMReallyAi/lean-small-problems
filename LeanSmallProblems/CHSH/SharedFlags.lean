module
public import LeanSmallProblems.CHSH.Shared

/-! # Pair thresholds, nonattainment and visible flags

The pair index type can represent all unordered pairs. The menu can be infinite.
These are the order and scalar parts of the TV reduction.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Flags

def loss (c : ℝ) := (Real.sqrt (2+2*c) + Real.sqrt (2-2*c) - 2) / 8

theorem loss_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    loss b < loss a := by
  have aux (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      (Real.sqrt (2+2*x) + Real.sqrt (2-2*x))^2 =
        4 + 2 * Real.sqrt ((2+2*x)*(2-2*x)) := by
    rw [Real.sqrt_mul (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2+2*x by linarith),
      Real.sq_sqrt (show 0 ≤ 2-2*x by linarith)]
  have h := Real.sqrt_lt_sqrt (show 0 ≤ (2+2*b)*(2-2*b) by
    exact mul_nonneg (by linarith) (by linarith))
    (show (2+2*b)*(2-2*b) < (2+2*a)*(2-2*a) by nlinarith)
  have lt : Real.sqrt (2+2*b) + Real.sqrt (2-2*b) <
      Real.sqrt (2+2*a) + Real.sqrt (2-2*a) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [aux a ha (hab.le.trans hb), aux b (ha.trans hab.le) hb]
    linarith
  unfold loss
  linarith

variable {I S : Type*} [Fintype I]

omit [Fintype I] in
theorem worst_pair [Finite I] [Nonempty I] (c : I → ℝ) (lo : ∀ i, 0 ≤ c i) (hi : ∀ i, c i ≤ 1) :
    ∃ j, (∀ i, c j ≤ c i) ∧ (∀ i, loss (c i) ≤ loss (c j)) := by
  let _ := Fintype.ofFinite I
  obtain ⟨j, _, hj⟩ := univ.exists_min_image c univ_nonempty
  refine ⟨j, fun i => hj i (mem_univ i), fun i => ?_⟩
  rcases (hj i (mem_univ i)).eq_or_lt with h|h
  · exact le_of_eq (congrArg loss h.symm)
  exact (loss_lt (lo j) h (hi i)).le

/-- It suffices to attain the supremum only for pairs at the minimum. -/
theorem exact_menu (v : I → S → ℝ) (c : I → ℝ)
    (sup : ∀ i, IsLUB (Set.range (v i)) (c i))
    (m : ℝ) (low : ∀ i, m ≤ c i) :
    (∃ T : Finset S, T.card ≤ Fintype.card I ∧ ∀ i, ∃ s ∈ T, m ≤ v i s) ↔
    ∀ i, c i = m → ∃ s, v i s = m := by
  classical
  constructor
  · rintro ⟨T, -, hit⟩ i hi
    obtain ⟨s, -, hs⟩ := hit i
    exact ⟨s, le_antisymm ((sup i).1 (Set.mem_range_self s) |>.trans_eq hi) hs⟩
  intro h
  have ex (i : I) : ∃ s, m ≤ v i s := by
    rcases (low i).eq_or_lt with e|e
    · obtain ⟨s,hs⟩ := h i e.symm
      exact ⟨s,hs.ge⟩
    obtain ⟨_,⟨s,rfl⟩,hs,-⟩ := (sup i).exists_between e
    exact ⟨s,hs.le⟩
  choose f hf using ex
  exact ⟨univ.image f, card_image_le.trans (card_le_univ _),
    fun i => ⟨f i, mem_image_of_mem _ (mem_univ i), hf i⟩⟩

theorem near_menu (v : I → S → ℝ) (c : I → ℝ)
    (sup : ∀ i, IsLUB (Set.range (v i)) (c i))
    (e : ℝ) (he : 0 < e) :
    ∃ T : Finset S, T.card ≤ Fintype.card I ∧ ∀ i, ∃ s ∈ T, c i - e < v i s := by
  classical
  have ex (i : I) : ∃ s, c i - e < v i s := by
    obtain ⟨_,⟨s,rfl⟩,hs,-⟩ := (sup i).exists_between (sub_lt_self _ he)
    exact ⟨s,hs⟩
  choose f hf using ex
  exact ⟨univ.image f, card_image_le.trans (card_le_univ _),
    fun i => ⟨f i, mem_image_of_mem _ (mem_univ i), hf i⟩⟩

/-- One flag. Balanced positive and negative weights cancel the chosen coupling. -/
theorem balanced (a b q l u : I → ℝ) (t : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (cap : ∀ i, a i + b i ≤ q i)
    (bal : ∑ i, a i = ∑ i, b i) :
    ∑ i, (a i * l i - b i * u i) ≤
      ∑ i, q i * max 0 (max (l i - t) (t - u i)) := by
  have z : ∑ i, (a i - b i) * t = 0 := by
    rw [← sum_mul, sum_sub_distrib, bal, sub_self, zero_mul]
  have aux (u : ℝ) : u = u + ∑ i, (a i - b i) * t := by rw [z, add_zero]
  rw [aux (∑ i, q i * _), ← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  let d := max 0 (max (l i - t) (t - u i))
  have hd : 0 ≤ d := le_max_left _ _
  have x : l i - t ≤ d := le_max_of_le_right (le_max_left _ _)
  have y : t - u i ≤ d := le_max_of_le_right (le_max_right _ _)
  change _ ≤ q i * d + _
  nlinarith [mul_le_mul_of_nonneg_left x (ha i), mul_le_mul_of_nonneg_left y (hb i),
    mul_le_mul_of_nonneg_right (cap i) hd]

theorem chain_gap : loss (1/2) < (3 * Real.sqrt 3 - 4) / 12 := by
  unfold loss
  norm_num
  have h : (5:ℝ)/3 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

def angle (d : ℝ) := (d + Real.sqrt (1-d^2) - 1) / 4

theorem flag_gap :
    angle (124/125) < 4/5 * angle (99/100) + 1/10 * angle (24/25) := by
  have h1 : Real.sqrt (1-((124:ℝ)/125)^2) < 127/1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : (14:ℝ)/100 < Real.sqrt (1-((99:ℝ)/100)^2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : (279:ℝ)/1000 < Real.sqrt (1-((24:ℝ)/25)^2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold angle
  linarith

end CHSH.Quantum.Shared.Flags
