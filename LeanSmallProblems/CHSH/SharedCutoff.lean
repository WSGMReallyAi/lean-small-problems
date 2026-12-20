module
public import LeanSmallProblems.CHSH.SharedPrices

/-! # The first conflicting letter in a hashed prediction problem

For the last setting one retains a coherent sum and a sum of squared norms.
Three-wise uniform tags suffice for the estimate. Registers for the other
settings can be included in the real Hilbert space.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Cutoff
open Spin

variable {H A S Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype A] [Fintype S] [Fintype Z]

/-- A family of effects given together with their positive square roots. -/
structure Frame (H A : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype A] (C : ℝ) where
  V : A → Op H
  sym : ∀ a x y, ⟪V a x, y⟫ = ⟪x, V a y⟫
  bd : ∀ x, ∑ a, ‖V a x‖ ^ 2 ≤ C * ‖x‖ ^ 2
  pos : 0 ≤ C

variable {C : ℝ} (F : Frame H A C)

namespace Frame
def effect (a : A) : Op H := (F.V a).comp (F.V a)

theorem row (B : Finset A) (x : A → H) :
    ‖∑ a ∈ B, F.effect a (x a)‖ ^ 2 ≤ C * ∑ a ∈ B, ‖F.V a (x a)‖ ^ 2 := by
  let y := ∑ a ∈ B, F.effect a (x a)
  have h : ‖y‖ ^ 2 ≤ ∑ a ∈ B, ‖F.V a y‖ * ‖F.V a (x a)‖ := by
    calc
      _ = ⟪y, ∑ a ∈ B, F.effect a (x a)⟫ := (real_inner_self_eq_norm_sq y).symm
      _ ≤ _ := by
        rw [inner_sum]
        exact sum_le_sum fun a _ => by
          rw [effect, LinearMap.comp_apply, ← F.sym]
          exact real_inner_le_norm _ _
  have by' : ∑ a ∈ B, ‖F.V a y‖ ^ 2 ≤ C * ‖y‖ ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)).trans (F.bd y)
  have k := (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    ((sum_mul_sq_le_sq_mul_sq B (fun a => ‖F.V a y‖) (fun a => ‖F.V a (x a)‖)).trans
      (mul_le_mul_of_nonneg_right by' (sum_nonneg fun _ _ => sq_nonneg _)))
  change ‖y‖ ^ 2 ≤ _
  by_cases e : y = 0
  · rw [e, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg F.pos (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < ‖y‖ ^ 2 by positivity)
  linarith

theorem release [DecidableEq Z] (f : A → Z) (x : A → H) :
    ∑ z, ‖∑ a ∈ univ with f a = z, F.effect a (x a)‖ ^ 2 ≤
      C * ∑ a, ‖F.V a (x a)‖ ^ 2 := by
  refine (sum_le_sum (s := univ) (fun z _ => F.row (univ.filter fun a => f a = z) x)).trans_eq ?_
  rw [← mul_sum, sum_fiberwise]

theorem marked [DecidableEq Z] (f : A → Z) (x : A → H) :
    ∑ z, ‖∑ a ∈ univ with f a = z, F.effect a (x a)‖ ^ 2 ≤
      C ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  have h (a : A) : ‖F.V a (x a)‖ ^ 2 ≤ C * ‖x a‖ ^ 2 :=
    (single_le_sum (f := fun b => ‖F.V b (x a)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans (F.bd _)
  refine (F.release f x).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun a _ => h a)) F.pos |>.trans_eq ?_)
  rw [← mul_sum, ← mul_assoc, sq]

theorem singleton [DecidableEq Z] (f : A → Z) (x : H) :
    ∑ z, ‖∑ a ∈ univ with f a = z, F.effect a x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
  refine (F.release f (fun _ => x)).trans ((mul_le_mul_of_nonneg_left (F.bd x) F.pos).trans_eq ?_)
  rw [← mul_assoc, sq C]

end Frame

omit [Fintype A] in
/-- A vector second moment, used conditional on a specified letter's tag. -/
lemma moment [DecidableEq A] (p : S → ℝ) (k : S → A → ℝ)
    (B : Finset A) (x : A → H) (q : ℝ)
    (gram : ∀ i ∈ B, ∀ j ∈ B, ∑ s, p s * (k s i * k s j) =
      (if i = j then q - q ^ 2 else 0) + q ^ 2) :
    ∑ s, p s * ‖∑ i ∈ B, k s i • x i‖ ^ 2 =
      (q - q ^ 2) * (∑ i ∈ B, ‖x i‖ ^ 2) + q ^ 2 * ‖∑ i ∈ B, x i‖ ^ 2 := by
  have expand (s : S) : p s * ‖∑ i ∈ B, k s i • x i‖ ^ 2 =
      ∑ i ∈ B, ∑ j ∈ B, (p s * (k s i * k s j)) * ⟪x i, x j⟫ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, mul_sum, mul_assoc]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (x j)]
  simp_rw [expand]
  rw [sum_comm, ← real_inner_self_eq_norm_sq, sum_inner, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, inner_sum, mul_sum]
  have row (j : A) (hj : j ∈ B) :
      ∑ s, p s * (k s i * k s j) * ⟪x i, x j⟫ =
        (if i = j then (q - q ^ 2) * ⟪x i, x j⟫ else 0) + q ^ 2 * ⟪x i, x j⟫ := by
    rw [← sum_mul, gram i hi j hj, add_mul, ite_mul, zero_mul]
  rw [sum_congr rfl row, sum_add_distrib,
    sum_ite_eq_of_mem B i (fun j => (q - q ^ 2) * ⟪x i, x j⟫) hi, real_inner_self_eq_norm_sq]

variable [DecidableEq A] [DecidableEq Z]

def hit (f : A → Z) (b i : A) : ℝ := if f i = f b then 1 else 0

def others (f : A → Z) (x : A → H) (b : A) : H :=
  ∑ a ∈ univ.erase b, hit f b a • x a

variable (p : S → ℝ) (f : S → A → Z) (x : A → H) (q : ℝ)

def TagMoments : Prop := ∀ b i, i ≠ b → ∀ j, j ≠ b →
  ∑ s, p s * (hit (f s) b i * hit (f s) b j) =
    (if i = j then q - q ^ 2 else 0) + q ^ 2

omit [Fintype Z] in
lemma oneCollision (hq : 0 ≤ q) (gram : TagMoments p f q) (b : A) :
    ∑ s, p s * ‖F.V b (others (f s) x b)‖ ^ 2 ≤
      q * (∑ a, ‖F.V b (x a)‖ ^ 2) +
      2 * q ^ 2 * (‖F.V b (∑ a, x a)‖ ^ 2 + ‖F.V b (x b)‖ ^ 2) := by
  let B := univ.erase b
  simp only [others, map_sum, map_smul]
  rw [moment p (fun s => hit (f s) b) B (fun i => F.V b (x i)) q
    (fun i hi j hj => gram b i (mem_erase.mp hi).1 j (mem_erase.mp hj).1)]
  refine add_le_add ?_ ?_
  · exact mul_le_mul (sub_le_self _ (sq_nonneg _))
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) hq
  · rw [sum_erase_eq_sub (mem_univ b), mul_assoc, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖∑ a, F.V b (x a)‖ - ‖F.V b (x b)‖)])

/-- One collision at the last setting. Both bounds on the prefix matter. -/
theorem collision (hp : ∀ s, 0 ≤ p s) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (gram : TagMoments p f q) {B : ℝ}
    (separate : ∑ a, ‖x a‖ ^ 2 ≤ B) (together : ‖∑ a, x a‖ ^ 2 ≤ B) :
    ∑ s, p s * (∑ z, ‖∑ b ∈ univ with f s b = z,
      F.effect b (others (f s) x b)‖ ^ 2) ≤ 5 * q * C ^ 2 * B := by
  have hc := F.pos
  have hb : 0 ≤ B := le_trans (sq_nonneg _) together
  have allPairs : ∑ b, ∑ a, ‖F.V b (x a)‖ ^ 2 ≤ C * B := by
    rw [sum_comm]
    refine (sum_le_sum fun a _ => F.bd (x a)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left separate hc
  have diag : ∑ b, ‖F.V b (x b)‖ ^ 2 ≤ C * B := by
    refine le_trans (sum_le_sum ?_) allPairs
    exact fun b _ => single_le_sum (f := fun a => ‖F.V b (x a)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ b)
  have coh := (F.bd (∑ a, x a)).trans (mul_le_mul_of_nonneg_left together hc)
  refine (sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (F.release (f s) (others (f s) x)) (hp s)).trans ?_
  simp_rw [mul_left_comm (p _) C, ← mul_sum]
  refine le_trans (b := C * (5 * q * C * B)) (mul_le_mul_of_nonneg_left ?_ hc)
    (by exact le_of_eq (by ring))
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun b _ => oneCollision F p f x q hq gram b).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  have h1 := mul_le_mul_of_nonneg_left allPairs hq
  have h2 := mul_le_mul_of_nonneg_left (add_le_add coh diag) (show 0 ≤ 2 * q ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show q ^ 2 ≤ q by nlinarith)
    (mul_nonneg hc hb)
  linarith

theorem overhead {h τ e : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1 / 4) (he : e ≤ τ) :
    (h + τ) * (1 + τ + e) ≤ h + 4 * τ := by
  nlinarith [mul_le_mul_of_nonneg_left he (add_nonneg hh ht),
    mul_le_mul_of_nonneg_right h1 ht, mul_le_mul_of_nonneg_left ht' ht]

/-- Select one seed for all prices on a finite net. -/
theorem commonSeed {I : Type*} [Fintype I]
    (hp : ∀ s, 0 ≤ p s) (mass : ∑ s, p s = 1)
    (loss : I → S → ℝ) (pos : ∀ i s, 0 ≤ loss i s) {a : ℝ}
    (avg : ∀ i, ∑ s, p s * loss i s ≤ a) :
    ∃ s, ∀ i, loss i s ≤ Fintype.card I * a := by
  have bound : ∑ s, p s * (∑ i, loss i s) ≤ Fintype.card I * a := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => avg i).trans_eq (by simp)
  have ex : ∃ s, ∑ i, loss i s ≤ (Fintype.card I : ℝ) * a := by
    by_contra! h
    have ex' : ∃ s, 0 < p s := by
      by_contra! hn
      have := sum_nonpos (s := univ) (fun s _ => hn s)
      linarith
    obtain ⟨t, ht⟩ := ex'
    have less : ∑ s, p s * ((Fintype.card I : ℝ) * a) <
        ∑ s, p s * (∑ i, loss i s) := sum_lt_sum
      (fun s _ => mul_le_mul_of_nonneg_left (h s).le (hp s))
      ⟨t, mem_univ t, mul_lt_mul_of_pos_left (h t) ht⟩
    rw [← sum_mul, mass, one_mul] at less
    exact (not_lt_of_ge bound) less
  obtain ⟨s, hs⟩ := ex
  exact ⟨s, fun i => le_trans (single_le_sum (f := fun j => loss j s)
    (fun j _ => pos j s) (mem_univ i)) hs⟩

end CHSH.Quantum.Shared.Cutoff
