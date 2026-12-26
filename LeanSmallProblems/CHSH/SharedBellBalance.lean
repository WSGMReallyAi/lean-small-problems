module
public import LeanSmallProblems.CHSH.Shared

/-! # Balancing the parasitic directions of a finite family of Bell pairs

Only finite sums over an arbitrary alphabet are used.  The column bound
gives an exact linear solve with nonnegative masses and signed controls.
The last results verify the scalar budget of the construction. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BellBalance

variable {K : Type*} [Fintype K] (J : K → K → ℝ)

def ColBound : Prop := ∀ j, ∑ i, |J i j| ≤ (1:ℝ) / 2

def mag (J : K → K → ℝ) (i j : K) : ℝ := |J i j|

def act (x : K → ℝ) (i : K) : ℝ := ∑ j, J i j * x j

def size (x : K → ℝ) : ℝ := ∑ i, |x i|

theorem dominate (x : K → ℝ) (i : K) :
    |act J x i| ≤ act (mag J) (fun j => |x j|) i := by
  unfold act mag
  simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => J i j * x j) univ

theorem total (hc : ColBound J) (x : K → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i, act (mag J) x i ≤ (∑ j, x j) / 2 := by
  unfold act mag
  rw [sum_comm, sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hc j) (hx j)).trans (by linarith)

theorem contraction (hc : ColBound J) (x : K → ℝ) :
    size (act J x) ≤ size x / 2 :=
  (sum_le_sum (fun i _ => dominate J x i)).trans (total J hc _ (fun _ => abs_nonneg _))

def system : (K → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun x i := x i - act J x i
  map_add' x y := by
    ext i
    simp [act, mul_add, sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp [act, mul_left_comm _ c, ← mul_sum, mul_sub]

theorem injective (hc : ColBound J) : Function.Injective (system J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : act J x = x := by
    ext i
    exact (sub_eq_zero.mp (congrFun hx i)).symm
  have h := contraction J hc x
  rw [he] at h
  have hx0 : size x = 0 := by
    have : 0 ≤ size x := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  exact funext fun i => abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hx0 i (mem_univ i))

theorem solve_unique (hc : ColBound J) (r : K → ℝ) :
    ∃! x, ∀ i, x i - act J x i = r i := by
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (injective J hc) r
  exact ⟨x, fun i => congrFun hx i, fun y hy => injective J hc ((funext hy).trans hx.symm)⟩

theorem mag_bound (hc : ColBound J) : ColBound (mag J) := by
  simpa [ColBound, mag] using hc

theorem nonneg_solution (hc : ColBound J) (x r : K → ℝ)
    (hr : ∀ i, 0 ≤ r i) (he : ∀ i, x i - act (mag J) x i = r i) (i : K) : 0 ≤ x i := by
  let p (i : K) := |x i| - x i
  have hp (i : K) : 0 ≤ p i := sub_nonneg.mpr (le_abs_self _)
  have hle (i : K) : p i ≤ act (mag J) p i := by
    have hb := dominate (mag J) x i
    have ha := abs_add_le (r i) (act (mag J) x i)
    rw [abs_of_nonneg (hr i), show r i + act (mag J) x i = x i from by linarith [he i]] at ha
    have hq : act (mag J) p i =
        act (mag (mag J)) (fun j => |x j|) i - act (mag J) x i := by
      simp [act, mag, p, mul_sub, sum_sub_distrib]
    rw [hq]
    unfold p
    linarith [he i]
  have hs : ∑ i, p i ≤ (∑ i, p i) / 2 :=
    (sum_le_sum fun i _ => hle i).trans (total J hc p hp)
  have hx : ∑ i, p i = 0 := by
    have h0 := sum_nonneg (s := univ) (fun i _ => hp i)
    linarith
  have hy := (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hx i (mem_univ i)
  exact (abs_eq_self.mp (sub_eq_zero.mp hy))

theorem control (hc : ColBound J) (r : K → ℝ) :
    ∃ H x : K → ℝ, (∀ i, 0 ≤ H i) ∧ (∀ i, |x i| ≤ H i) ∧
    (∀ i, x i + act J H i = r i) ∧ ∑ i, H i ≤ 2 * size r := by
  obtain ⟨H, he, _⟩ := solve_unique (mag J) (mag_bound J hc) (fun i => |r i|)
  have hH := nonneg_solution J hc H _ (fun i => abs_nonneg (r i)) he
  refine ⟨H, fun i => r i - act J H i, hH, fun i => ?_, fun i => sub_add_cancel _ _, ?_⟩
  · have h := dominate J H i
    simp_rw [abs_of_nonneg (hH _)] at h
    exact (abs_sub _ _).trans (by linarith [he i])
  · have hq := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => he i)
    rw [sum_sub_distrib] at hq
    unfold size
    linarith [total J hc H hH]

theorem realize (hc : ColBound J) {κ : ℝ} (hk : 0 < κ) (r : K → ℝ) :
    ∃ w σ : K → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, |σ i| ≤ 1) ∧
      (∀ i, κ * (w i * σ i + act J w i) = r i) ∧
      ∑ i, w i ≤ 2 * size r / κ := by
  obtain ⟨H, x, hH, hx, he, hs⟩ := control J hc r
  refine ⟨fun i => H i / κ, fun i => x i / H i, fun i => div_nonneg (hH i) hk.le,
    fun i => ?_, fun i => ?_, ?_⟩
  · rcases (hH i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [abs_div, abs_of_pos hi, div_le_iff₀ hi, one_mul]
    exact hx i
  · have hp : H i * (x i / H i) = x i := by
      rcases (hH i).eq_or_lt with hi|hi
      · have h0 := abs_nonpos_iff.mp ((hx i).trans hi.ge)
        simp [h0]
      exact mul_div_cancel₀ _ hi.ne'
    have hq : act J (fun i => H i / κ) i = act J H i / κ := by
      simp [act, ← mul_div_assoc, sum_div]
    rw [hq, div_mul_eq_mul_div, hp, ← add_div, mul_div_cancel₀ _ hk.ne', he]
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right hs hk.le

/-- The unsharp real qubit measurement lies in the unit disk. -/
theorem measurement (t σ : ℝ) (h : |σ| ≤ 1) :
    ((1 - t ^ 2) / (1 + t ^ 2))^2 + (σ * (2 * t / (1 + t ^ 2)))^2 ≤ 1 := by
  have hs : 0 ≤ 1 - σ ^ 2 := by nlinarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp
  nlinarith [mul_nonneg (sq_nonneg t) hs]

def kappa (t : ℝ) := t / (2 * (1 + t ^ 2))

theorem kappa_bound {s : ℝ} (hs : 1 ≤ s) :
    0 < kappa (1 / (2 * s)) ∧ 1 ≤ 5 * s * kappa (1 / (2 * s)) := by
  have hp : 0 < s := by linarith
  unfold kappa
  refine ⟨by positivity, ?_⟩
  field_simp
  nlinarith

theorem sparse_bound {s : ℝ} (hs : 0 < s)
    (S : K → Finset K) (hS : ∀ j, ((S j).card : ℝ) ≤ s)
    (hz : ∀ i j, i ∉ S j → J i j = 0)
    (hb : ∀ i j, |J i j| ≤ 1 / (2 * s)) : ColBound J := by
  intro j
  rw [← sum_subset (subset_univ (S j)) (fun i _ hi => by simp [hz i j hi])]
  apply (sum_le_sum (s := S j) fun i _ => hb i j).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hS j) (by positivity : 0 ≤ 1 / (2 * s))).trans
  field_simp
  norm_num

theorem branch_weight {s n δ : ℝ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 ≤ δ)
    {r : K → ℝ} (hr : size r ≤ 2 * s * n * (n + 1) * δ)
    {w : K → ℝ} (hw : ∑ i, w i ≤ 2 * size r / kappa (1 / (2 * s))) :
    ∑ i, w i ≤ 20 * s ^ 2 * n * (n + 1) * δ := by
  have hp : 0 < s := by linarith
  have hq : 0 < n := by linarith
  have hk := kappa_bound hs
  apply hw.trans
  rw [div_le_iff₀ hk.1]
  have h0 : 0 ≤ 4 * s * n * (n + 1) * δ := by positivity
  linarith [mul_le_mul_of_nonneg_left hk.2 h0]

theorem mass_budget {s n δ η W : ℝ} (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 ≤ δ)
    (hr : δ ≤ η / (12 * s ^ 2 * n * (n + 1))) (hw : W ≤ 20 * s ^ 2 * n * (n + 1) * δ) :
    n * δ + s * (n + 1) * δ + W / 2 ≤ η := by
  have hp : 0 < s := by linarith
  have hq : 0 < n := by linarith
  have h1 : 1 ≤ s * n := one_le_mul_of_one_le_of_one_le hs hn
  have h2 : 1 ≤ s ^ 2 * (n + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  have hr' := (le_div_iff₀ (by positivity : 0 < 12 * s ^ 2 * n * (n + 1))).mp hr
  linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ s * (n + 1) * δ),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ n * δ)]

/-- A zero-sum adjustment at one letter is charged only to the larger
of the initial positive and negative masses. -/
theorem subtree_l1 [DecidableEq K] (v : K → ℝ) {a : ℝ}
    (hp : ∑ i, max (v i) 0 ≤ a) (hn : ∑ i, max (-v i) 0 ≤ a) (b : K) :
    ∑ i, |v i - if i = b then ∑ j, v j else 0| ≤ 2 * a := by
  let S := univ.erase b
  have hpos : ∑ i ∈ S, max (v i) 0 ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => le_max_right _ _).trans hp
  have hneg : ∑ i ∈ S, max (-v i) 0 ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => le_max_right _ _).trans hn
  have hv : ∑ i, v i = v b + ∑ i ∈ S, v i := (add_sum_erase _ _ (mem_univ b)).symm
  have hs : ∑ i ∈ S, |v i - if i = b then ∑ j, v j else 0| =
      ∑ i ∈ S, |v i| := sum_congr rfl fun i hi => by
        rw [ite_eq_right (mem_erase.mp hi).1, sub_zero]
  have e1 : ∑ i ∈ S, |v i| = (∑ i ∈ S, max (v i) 0) + ∑ i ∈ S, max (-v i) 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by grind
  have e2 : ∑ i ∈ S, v i = (∑ i ∈ S, max (v i) 0) - ∑ i ∈ S, max (-v i) 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by grind
  rw [← add_sum_erase _ _ (mem_univ b), hs, ite_eq_left rfl, hv, e1, e2]
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

theorem construction_budget (hc : ColBound J) {s n δ η : ℝ}
    (hs : 1 ≤ s) (hn : 1 ≤ n) (hd : 0 ≤ δ)
    (hη : δ ≤ η / (12 * s ^ 2 * n * (n + 1))) (r : K → ℝ)
    (hr : size r ≤ 2 * s * n * (n + 1) * δ) :
    ∃ w σ : K → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, |σ i| ≤ 1) ∧
      (∀ i, kappa (1 / (2 * s)) * (w i * σ i + act J w i) = r i) ∧
      n * δ + s * (n + 1) * δ + (∑ i, w i) / 2 ≤ η := by
  obtain ⟨w, σ, hw, hb, he, ht⟩ := realize J hc (kappa_bound hs).1 r
  exact ⟨w, σ, hw, hb, he, mass_budget hs hn hd hη (branch_weight hs hn hd hr ht)⟩

end CHSH.Quantum.Shared.BellBalance
