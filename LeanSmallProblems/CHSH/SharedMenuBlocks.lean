module
public import LeanSmallProblems.CHSH.SharedMenuSpectrum

/-! # Real head and constant blocks of the three-answer score matrix

The shift is the explicit companion endomorphism from SharedMenuSpectrum.
This file checks the exceptional blocks and the positive solution. -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.MenuSpectrum
open Finset Module

variable {g : ℕ} (hg : 2 ≤ g)

abbrev gate (hg : 2 ≤ g) := shift ℝ ℝ g hg

theorem gate_bounds (x : Fin g → ℝ) {b c : ℝ} (hb : b ≤ 0) (hc : 0 ≤ c)
    (hl : ∀ i, b ≤ x i) (hu : ∀ i, x i ≤ c) (i : Fin g) :
    2 * b ≤ gate hg x i ∧ gate hg x i ≤ 2 * c := by
  unfold gate
  by_cases hi : i.val + 1 < g
  · rw [shift_forward ℝ hg _ i hi]
    constructor <;> linarith [hl ⟨_, hi⟩, hu ⟨_, hi⟩]
  · have he : i.val + 1 = g := by omega
    rw [shift_wrap ℝ hg _ i he]
    constructor <;>
      linarith [hl ⟨0, by omega⟩, hl ⟨1, by omega⟩, hu ⟨0, by omega⟩, hu ⟨1, by omega⟩]

theorem gate_sum (x : Fin g → ℝ) :
    ∑ i, gate hg x i = (∑ i, x i) + x ⟨1, by omega⟩ := by
  cases g with
  | zero => omega
  | succ n =>
    have hn (i : Fin n) : gate hg x i.castSucc = x i.succ := by
      exact shift_forward ℝ hg x i.castSucc (by simp)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ x]
    simp_rw [hn]
    unfold gate
    rw [shift_wrap ℝ hg _ (Fin.last n) rfl]
    change (∑ i : Fin n, x i.succ) + (x 0 + x _) = _
    ring

/-- Strict row dominance. The real sign can take either value. -/
theorem gate_kernel {a s : ℝ} (ha : 2 < a) (hs : |s| = 1) (x : Fin g → ℝ)
    (h : ∀ i, a * x i + s * gate hg x i = 0) : x = 0 := by
  have ho : (univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => |x i|) ho
  have hu (i) := abs_le.mp (hj i (mem_univ _))
  have hn := abs_nonneg (x j)
  have hq := gate_bounds hg x (neg_nonpos.mpr hn) hn
    (fun i => (hu i).1) (fun i => (hu i).2) j
  have hw : |gate hg x j| ≤ 2 * |x j| := abs_le.mpr (by constructor <;> linarith)
  have he : a * |x j| ≤ 2 * |x j| := by
    have e := congrArg abs (show a * x j = -(s * gate hg x j) by linarith [h j])
    rw [abs_mul, abs_of_pos (show 0 < a by linarith), abs_neg, abs_mul, hs, one_mul] at e
    rwa [e]
  have hz : |x j| = 0 := by nlinarith
  funext i
  exact abs_nonpos_iff.mp ((hj i (mem_univ _)).trans_eq hz)

theorem gate_exists {a s : ℝ} (ha : 2 < a) (hs : |s| = 1) :
    ∃ x : Fin g → ℝ, ∀ i, a * x i + s * gate hg x i = 1 := by
  let F : End ℝ (Fin g → ℝ) := a • (1 : End ℝ (Fin g → ℝ)) + s • gate hg
  have hf : Function.Injective F := by
    intro x y he
    have hn : F (x - y) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    exact gate_kernel hg ha hs _ (fun i => congrFun hn i)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hf (fun _ => 1)
  exact ⟨v, fun i => congrFun hv i⟩

theorem gate_pos_add {a : ℝ} (ha : 2 < a) (x : Fin g → ℝ)
    (h : ∀ i, a * x i + gate hg x i = 1) : ∀ i, 0 < x i := by
  have ho : (univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := exists_min_image univ x ho
  obtain ⟨k, _, hk⟩ := exists_max_image univ x ho
  have hup (i) := hk i (mem_univ _)
  have hlo (i) := hj i (mem_univ _)
  intro i
  by_contra! hi
  have hm := (hlo i).trans hi
  have hM : 0 ≤ x k := by
    by_contra! hn
    have hw := (gate_bounds hg x hm le_rfl hlo (fun i => (hup i).trans hn.le) k).2
    nlinarith [h k]
  have hb := gate_bounds hg x hm hM hlo hup
  have h₁ : 1 ≤ a * x j + 2 * x k := by linarith [(hb j).2, h j]
  have h₂ : a * x k + 2 * x j ≤ 1 := by linarith [(hb k).1, h k]
  have h₃ : x k ≤ x j := by nlinarith
  nlinarith

theorem gate_pos_sub {r : ℝ} (hr : 2 < r) (x : Fin g → ℝ)
    (h : ∀ i, r * x i - gate hg x i = 1) : ∀ i, 0 < x i := by
  have ho : (univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hj⟩ := exists_min_image univ x ho
  obtain ⟨k, _, hk⟩ := exists_max_image univ x ho
  intro i
  by_contra! hi
  have hm := (hj i (mem_univ _)).trans hi
  have hb := (gate_bounds hg x hm (le_max_right (x k) 0)
    (fun t => hj t (mem_univ _)) (fun t => (hk t (mem_univ _)).trans (le_max_left _ _)) j).1
  nlinarith [h j]

/-- If (aI+R)x is constant, at most one x has that image. -/
theorem gate_unique {a s t : ℝ} (ha : 2 < a) (hs : |s| = 1) (x y : Fin g → ℝ)
    (hx : ∀ i, a * x i + s * gate hg x i = t)
    (hy : ∀ i, a * y i + s * gate hg y i = t) : x = y := by
  apply sub_eq_zero.mp
  apply gate_kernel hg ha hs
  intro i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply]
  linarith [hx i, hy i]

/-- The head block aI + R - uJ has trivial kernel. -/
theorem head_block {a u : ℝ} (ha : 2 < a) (hu : a + 2 < g * u) (x : Fin g → ℝ)
    (h : ∀ i, a * x i + gate hg x i = u * ∑ j, x j) : x = 0 := by
  obtain ⟨v, hv⟩ := gate_exists hg ha (abs_one : |(1 : ℝ)| = 1)
  simp only [one_mul] at hv
  have vp := gate_pos_add hg ha v hv
  have vlo : (g : ℝ) ≤ (a + 2) * ∑ j, v j := by
    have he := sum_congr (s₁ := univ) rfl (fun i _ => hv i)
    rw [sum_add_distrib, ← mul_sum, gate_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at he
    have hs := single_le_sum (f := v) (fun i _ => (vp i).le)
      (mem_univ (⟨1, by omega⟩ : Fin g))
    linarith
  have hup : 0 < u := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) g) hn]
  have big : 1 < u * ∑ j, v j := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ a + 2 by linarith)
    linarith [mul_le_mul_of_nonneg_right vlo hup.le]
  let b := u * ∑ j, x j
  have he : x = b • v := by
    apply gate_unique hg (t := b) ha (abs_one : |(1 : ℝ)| = 1)
    · simpa [b] using h
    · intro i
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, one_mul]
      linear_combination b * hv i
  have hb : b = b * (u * ∑ j, v j) := by
    calc
      b = u * ∑ j, (b • v) j := by conv => rhs; rw [← he]
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring
  have hz : b = 0 := by
    by_contra hn
    have hh : 1 = u * ∑ j, v j := mul_left_cancel₀ hn (by rw [mul_one]; exact hb)
    linarith
  rw [he, hz, zero_smul]

/-- All constant outputs of -rI + R + cJ come from a single strictly
positive direction. The coefficient c may be arbitrary. -/
theorem constant_block {r : ℝ} (hr : 2 < r) :
    ∃ w : Fin g → ℝ, (∀ i, 0 < w i) ∧ (∀ i, r * w i - gate hg w i = 1) ∧
    ∀ (c : ℝ) (x : Fin g → ℝ), (∃ y : ℝ, ∀ i, -r * x i + gate hg x i +
      c * (∑ j, x j) = y) ↔ ∃ t : ℝ, x = t • w := by
  obtain ⟨w, hw⟩ := gate_exists hg hr (show |(-1 : ℝ)| = 1 by simp)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hw
  refine ⟨w, gate_pos_sub hg hr w hw, hw, ?_⟩
  intro c x
  constructor
  · rintro ⟨y, hy⟩
    let t := c * (∑ j, x j) - y
    refine ⟨t, gate_unique hg (t := t) hr (show |(-1 : ℝ)| = 1 by simp) _ _ ?_ ?_⟩
    · intro i
      dsimp [t]
      linarith [hy i]
    · intro i
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination t * hw i
  · rintro ⟨t, rfl⟩
    refine ⟨c * (∑ j, (t • w) j) - t, ?_⟩
    intro i
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linear_combination -t * hw i

/-- Half-integer accounting for the only place where two gains overlap.
Here d,r,s count head mismatches, ordinary nonmatches and non-successors. -/
theorem A_gain {d r s m : ℕ} (hm : 1 ≤ m) (hr : r ≤ m) (hrs : m ≤ r + s) :
    max 0 (max (2 - (d : ℤ) - r) (1 - (d : ℤ) - s)) =
      max 0 (2 - (d : ℤ) - r) + if 2 ≤ m ∧ d = 0 ∧ s = 0 then 1 else 0 := by
  split <;> omega

/-- Three top ties leave only the common scale. -/
theorem row_rigidity {u v w h : ℝ}
    (ht : w = u + v) (hs : u - v + w - h = 0) (hp : -u + v + w - h = 0) :
    u = v ∧ w = 2 * u ∧ h = w := by
  constructor
  · linarith
  constructor <;> linarith

end CHSH.Quantum.Shared.MenuSpectrum
