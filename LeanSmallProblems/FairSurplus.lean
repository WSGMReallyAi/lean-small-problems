module

public import LeanSmallProblems.FairEightAll
import Mathlib.Tactic.Linarith

/-! A population-independent relaxation of the shifted product criterion. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {d k : ℕ}

theorem rim_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : (d + 1) ^ 2 ≤ 4 * k + 11) (m : Nat.card G ≤ Nat.card I + k + min k d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  let t := Nat.card G - (Nat.card I + k)
  have td : t ≤ d := by unfold t; omega
  have tk : t ≤ k := by unfold t; omega
  by_cases big : 5 ≤ t
  · have := Nat.pow_le_pow_left (Nat.succ_le_succ td) 2
    exact rim_exact hu (d := t) ⟨big,tk,this.trans hd⟩ (by unfold t at *; omega)
  by_cases four : k = 4
  · subst k; exact eight_all hu (by omega)
  have bound : (t + 1) ^ 2 / 4 ≤ k + 1 := by
    have := Nat.pow_le_pow_left (show t + 1 ≤ 5 by omega) 2
    by_cases z : t = 4
    · omega
    have := Nat.pow_le_pow_left (show t + 1 ≤ 4 by omega) 2
    by_cases w : t = 3
    · omega
    have := Nat.pow_le_pow_left (show t + 1 ≤ 3 by omega) 2
    omega
  obtain ⟨Y,h,a,po,v⟩ := shifted_surplus hu hk bound (by unfold t at *; omega)
  exact ⟨Y,⟨h,a⟩,po,v⟩

theorem twice_four (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (le : k ≤ 4)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  rim_surplus (d := k) hu hk (by nlinarith [Nat.mul_le_mul_left k le]) (by omega)

/-- The full family of product inequalities reduces to one test,
independently of the chosen budget K. -/
def peak (n d : ℕ) : ℕ := min (n - 1) ((d + 1) / 2)

theorem product_peak {n K : ℕ} (pos : 0 < K) :
    (∀ a b : ℕ, a ≤ n → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ K + b) ↔
    peak n d * (d + 1 - peak n d) ≤ K := by
  let t := peak n d
  have cap : t ≤ n - 1 := min_le_left _ _
  have half : t ≤ (d + 1) / 2 := min_le_right _ _
  have sum : t + (d + 1 - t) = d + 1 := by omega
  change _ ↔ t * (d + 1 - t) ≤ K
  constructor
  · intro cond
    by_cases z : t = 0
    · simp [z]
    by_cases small : d + 1 - t ≤ 1
    · rw [show t = 1 by omega,one_mul]; omega
    have := cond (t + 1) (d + 1 - t) (by omega) (by omega) (by omega)
    rw [Nat.succ_mul] at this
    omega
  rintro bound (_|x) b ha _ room
  · simp
  rw [Nat.succ_mul]
  apply Nat.add_le_add_right
  apply le_trans _ bound
  have v := Nat.mul_le_mul_left x (show x + b ≤ d + 1 by omega)
  by_cases low : x ≤ t
  · have z := Nat.mul_le_mul_left (t - x) (show t + x ≤ d + 1 by omega)
    have e : t - x + x = t := by omega
    nlinarith
  have mid : d + 1 ≤ t + x := by unfold t peak at *; omega
  have := Nat.mul_le_mul_left (x - t) mid
  have e : x - t + t = x := by omega
  nlinarith

theorem peak_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (hd : d ≤ k)
    (bound : peak (Nat.card I) d * (d + 1 - peak (Nat.card I) d) ≤ k + 2)
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  let t := peak (Nat.card I) d
  change t * (d + 1 - t) ≤ k + 2 at bound
  by_cases half : t = (d + 1) / 2
  · apply rim_surplus (d := d) hu hk _ (by omega)
    have e : t + (d + 1 - t) = d + 1 := by omega
    rcases (show d + 1 = t + t ∨ d + 1 = t + t + 1 by omega) with h|h <;> nlinarith
  have lt : t < (d + 1) / 2 := lt_of_le_of_ne (min_le_right _ _) half
  have endpt : t = Nat.card I - 1 := by unfold t peak at *; omega
  by_cases n : 3 ≤ Nat.card I
  · rw [endpt] at bound
    exact frontier_fixed hu n hk (by omega) bound (by omega)
  obtain ⟨Y,h,a,po,v⟩ := shifted_product hu hk hd (by
    intro a b ha hb room
    by_cases h : a = 2
    · subst a; omega
    have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
    omega) m
  exact ⟨Y,⟨h,a⟩,po,v⟩

theorem rim_product (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (hd : d ≤ k)
    (cond : ∀ a b : ℕ, a ≤ Nat.card I → 2 ≤ b → a + b ≤ d + 2 → a * b ≤ k + b + 2)
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  peak_surplus hu hk hd ((product_peak (by omega : 0 < k + 2)).mp
    fun a b x y z ↦ by have := cond a b x y z; omega) m

/-- Preserve the earlier fixed - population bound and extend the 4k + 11
estimate to every population. -/
def rimGuarantee (n k : ℕ) : ℕ :=
  max (frontierGuarantee n k) (n + k + min k (Nat.sqrt (4 * k + 11) - 1))

theorem single_le_rim (n k : ℕ) : singleGuarantee n k ≤ rimGuarantee n k := by
  unfold singleGuarantee rimGuarantee
  split
  · exact le_rfl
  exact le_max_left _ _

theorem rim_guarantee (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ rimGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  rcases le_max_iff.mp m with a|a
  · exact frontier_guarantee hu hk a
  refine rim_surplus hu hk ?_ a
  have pos : 1 ≤ Nat.sqrt (4 * k + 11) := Nat.le_sqrt.mpr (by omega)
  rw [Nat.sub_add_cancel pos]
  exact Nat.sqrt_le' _

theorem rim_weak (hu : ∀ i, Monotone (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ rimGuarantee (Nat.card I) k) :
    ∃ Y, Partitioned Y ∧ WeakEfficient u Y ∧ UniformEF k u Y := by
  obtain ⟨Y,p,po,h⟩ := rim_guarantee (fun i ↦ FairDivision.refineValue.strict (hu i)) hk m
  exact ⟨Y,p,transfer_weak po h⟩

theorem rim_corners (hk : 0 < k)
    (m : Nat.card G ≤ rimGuarantee (Nat.card I) k) :
    Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) :=
  (uniform_cover_iff k).mpr fun _ hu ↦ rim_guarantee hu hk m

/-- Strict gain over the previous guarantee at every square or product of
consecutive integers k + 2 ≥ 6, for all n ≥ ⌊√(k + 2)⌋ + 3. -/
theorem product_step {n p b : ℕ} (hk : 4 ≤ k) (hp : 2 ≤ p)
    (lo : p ≤ b) (hi : b ≤ p + 1) (prod : p * b = k + 2) (hn : p + 3 ≤ n) :
    singleGuarantee n k + 1 = rimGuarantee n k ∧
    rimGuarantee n k = n + k + (p + b - 1) := by
  have sq : k + 2 < (p + 1) ^ 2 := by nlinarith [Nat.mul_le_mul_left p hi]
  have s := Nat.pow_le_pow_left (show p + 1 ≤ n - 2 by omega) 2
  have t := Nat.pow_le_pow_left (show p + 1 ≤ n - 1 by omega) 2
  have a : ¬ (4 ≤ n ∧ (n - 2) ^ 2 ≤ k + 2) := by omega
  have c : ¬ (3 ≤ n ∧ (n - 1) ^ 2 ≤ k + 2) := by omega
  have e : ¬ (1 < n ∧ (n - 1) ^ 2 ≤ k + 1) := by omega
  have near : 4 * k + 8 ≤ (p + b) ^ 2 ∧ (p + b) ^ 2 ≤ 4 * k + 9 := by
    rcases (show b = p ∨ b = p + 1 by omega) with h|h <;> subst b <;> constructor <;> nlinarith
  have room : p + b - 1 ≤ k := by
    by_cases h : p = 2
    · omega
    have := Nat.mul_le_mul_right b (show 3 ≤ p by omega)
    omega
  have x : p + b - 1 ≤ Nat.sqrt (4 * k + 7) := by
    apply Nat.le_sqrt.mpr
    have : p + b - 1 + 1 = p + b := by omega
    nlinarith [near.2]
  have y : Nat.sqrt (4 * k + 7) < p + b := Nat.sqrt_lt.mpr (by rw [← pow_two]; omega)
  have z : p + b ≤ Nat.sqrt (4 * k + 11) := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  have w : Nat.sqrt (4 * k + 11) < p + b + 1 := Nat.sqrt_lt.mpr (by nlinarith [near.1])
  rw [singleGuarantee,ite_eq_right a,rimGuarantee,frontierGuarantee,ite_eq_right c,
    shiftedGuarantee,ite_eq_right e]
  omega

end FairMany
