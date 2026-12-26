module
public import LeanSmallProblems.CHSH.SharedRectangleBasis

/-! # The common scale of the rectangle weights

The index set may be empty. This includes the three-input boundary.
The last ordinary input is kept separate from the other ordinary inputs. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Rectangle

theorem prod_degree {I : Type*} (h : I → ℝ) (hn : ∀ i, 0 ≤ h i) (s : Finset I) :
    1 + ∑ i ∈ s, h i ≤ ∏ i ∈ s, (1 + h i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hs := sum_nonneg (s := s) (fun j _ => hn j)
    have := mul_le_mul_of_nonneg_left ih (by linarith [hn i] : 0 ≤ 1 + h i)
    nlinarith [mul_nonneg (hn i) hs]

def gain (b p M : ℝ) : ℝ := b * p * M - 2 * p + 1

theorem gain_lower {I : Type*} [Fintype I] (h : I → ℝ) (hn : ∀ i, 0 ≤ h i)
    {b p : ℝ} (hb : 2 ≤ b) (hp : 0 ≤ p) :
    2 * (p * ∑ i, h i) + 1 ≤ gain b p (∏ i, (1 + h i)) := by
  have hm := prod_degree h hn univ
  have hs := sum_nonneg (s := univ) (fun i _ => hn i)
  have hx : 0 ≤ p * ∏ i, (1 + h i) := mul_nonneg hp (by linarith)
  unfold gain
  linarith [mul_le_mul_of_nonneg_left hm hp, mul_le_mul_of_nonneg_right hb hx]

theorem ratio_bounds {K c : ℝ} (hc : 0 ≤ c) (hg : 2 * c + 1 ≤ K) :
    0 ≤ c / K ∧ c / K < 1 / 2 ∧ 1 / K ≤ 1 - 2 * (c / K) := by
  have hK : 0 < K := by linarith
  refine ⟨div_nonneg hc hK.le, (div_lt_iff₀ hK).mpr (by linarith), ?_⟩
  field_simp
  linarith

/-- At an endpoint the total mass counts every rectangle only once.
Subtract the ordinary-coordinate contribution specified by flatness. -/
theorem balance_reduce (b p M H A B const : ℝ) (off : ℝ) :
    (const + b * p * M * B - (p - 1) * B - p * H * A * off) - (H * A + p * B) =
    (const - H * A) + gain b p M * B - (p * H) * A * off := by
  unfold gain
  ring

variable {Y : Type*} [DecidableEq Y] (o a b : Y)

def target (θ A : ℝ) : Y → ℝ :=
  profile o ((1 - θ) * A) ((1 - 2 * θ) * A)

def balance (K c A : ℝ) (B : Y → ℝ) (y : Y) : ℝ :=
  K * B y - c * A * (if y = o then 0 else 1)

variable {K c A : ℝ}

theorem balance_gap (hK : 0 < K) (y : Y) :
    balance o K c A (target o (c/K) A) y = (K - 2 * c) * A := by
  unfold balance target profile
  split <;> field_simp <;> ring

theorem target_scale (ha : a ≠ o) (hb : b ≠ o) (θ A : ℝ) :
    target o θ A a + target o θ A b - target o θ A o = A := by
  simp [target, profile, ha, hb]
  ring

theorem balance_iff (ha : a ≠ o) (hb : b ≠ o) (hK : 0 < K) (B : Y → ℝ) :
    (B a + B b - B o = A ∧ ∀ y, balance o K c A B y = balance o K c A B o) ↔
      B = target o (c/K) A := by
  constructor
  · rintro ⟨hs, he⟩
    have hh (y : Y) (hy : y ≠ o) : B y = B o + c/K * A := by
      have h := he y
      simp [balance, hy] at h
      field_simp
      linarith
    rw [hh a ha, hh b hb] at hs
    funext y
    by_cases hy : y = o
    · subst y
      simp [target, profile]
      linarith
    simp [target, profile, hy, hh y hy]
    linarith
  · rintro rfl
    exact ⟨target_scale o a b ha hb _ _, fun y => by rw [balance_gap o hK, balance_gap o hK]⟩

theorem target_pos (hc : 0 ≤ c) (hg : 2 * c + 1 ≤ K) (hA : 0 < A) (y : Y) :
    0 < target o (c/K) A y := by
  have he := (ratio_bounds hc hg).2.1
  unfold target profile
  split <;> exact mul_pos (by linarith) hA

theorem balance_stability (ha : a ≠ o) (hb : b ≠ o) (hK : 0 < K)
    (B : Y → ℝ) {ε κ : ℝ}
    (hs : |B a + B b - B o - A| ≤ κ)
    (he : ∀ y, |balance o K c A B y - balance o K c A B o| ≤ ε) (y : Y) :
    |B y - target o (c/K) A y| ≤ κ + 3 * (ε / K) := by
  have hd (j : Y) :
      |(B j - target o (c/K) A j) - (B o - target o (c/K) A o)| ≤ ε / K := by
    rw [le_div_iff₀ hK, mul_comm]
    nth_rw 1 [← abs_of_pos hK]
    rw [← abs_mul]
    have eq :
        K * ((B j - target o (c/K) A j) - (B o - target o (c/K) A o)) =
          balance o K c A B j - balance o K c A B o := by
      have h1 := balance_gap o (c := c) (A := A) hK j
      have h2 := balance_gap o (c := c) (A := A) hK o
      unfold balance at *
      linarith
    rw [eq]
    exact he j
  have hq := target_scale o a b ha hb (c/K) A
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have h1 := abs_le.mp (hd a)
  have h2 := abs_le.mp (hd b)
  have h3 := abs_le.mp (hd y)
  rw [abs_le]
  constructor <;> linarith

/-- The same estimate works for the unshifted complement rows and for
the half-shifted signed correction rows. -/
theorem target_recover_lb [Fintype Y] {k L mult : ℝ} (hk : 1 ≤ k)
    (hd : k < Fintype.card Y) (hc : 0 ≤ c) (hg : 2 * c + 1 ≤ K)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hm : 0 ≤ mult) (y : Y) :
    (mult * (A / K + L)) / ((Fintype.card Y - k) * k) ≤
      recover k (fun j => mult * (target o (c/K) A j + L)) y := by
  have hK : 0 < K := by linarith
  have hr := ratio_bounds hc hg
  have ht : A / K ≤ (1 - 2 * (c / K)) * A := by
    rw [div_eq_mul_one_div, mul_comm A]
    exact mul_le_mul_of_nonneg_right hr.2.2 hA
  have htop : (1 - 2 * (c/K)) * A ≤ (1 - c/K) * A :=
    mul_le_mul_of_nonneg_right (by linarith [hr.1]) hA
  have hh : (fun j => mult * (target o (c/K) A j + L)) =
      profile o (mult * ((1 - c/K) * A + L)) (mult * ((1 - 2 * (c/K)) * A + L)) := by
    funext j
    unfold target profile
    split <;> rfl
  rw [hh]
  have hk' : 0 < k := by linarith
  have hl : 0 ≤ (1 - 2 * (c/K)) * A := (div_nonneg hA hK.le).trans ht
  refine le_trans ?_ (recover_lower hk' hd o _ _ hk
    (mul_le_mul_of_nonneg_left (by linarith) hm) (by positivity) y)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm)
    (mul_nonneg (sub_pos.mpr hd).le hk'.le)

end CHSH.Quantum.Shared.Rectangle
