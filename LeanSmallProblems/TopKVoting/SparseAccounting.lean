module

public import LeanSmallProblems.TopKVoting.SparseFine

/-! # Where the common deficit goes, and when every charge is exact -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseAccounting
open SparseBatch SparseBlock SparseCoalitions

variable (B : Block) (r : Bool) (f : Plan B)

def lost (i : B.V) (d : Action B) := 1 - ∑ a, net B r i d a
def unused := ∑ i, ∑ d, f i d * lost B r i d
def excess (g : B.A → ℝ) := ∑ a, (total B r f a - g a)

lemma lost0 (i d) : 0 ≤ lost B r i d := by
  classical
  rcases d with _|⟨a,_|b⟩
  · simp [lost,net]
  · unfold lost
    rw [net]
    split <;> simp [Pi.single_apply]
  unfold lost
  rw [net]
  split <;> simp [Pi.single_apply,sum_sub_distrib]

lemma relay (i a b) : lost B r i (some (a,some b)) = 1 := by
  classical
  unfold lost
  rw [net]
  split <;> simp [Pi.single_apply,sum_sub_distrib]

variable {B r f} {U : Finset B.A} {w : B.V → ℝ} {g κ : B.A → ℝ}

lemma lost_nn (hf : Flow B r U w g κ f) : 0 ≤ unused B r f :=
  sum_nonneg fun i _ => sum_nonneg fun d _ => mul_nonneg (hf.nn i d) (lost0 B r i d)
lemma excess_nn (hf : Flow B r U w g κ f) : 0 ≤ excess B r f g :=
  sum_nonneg fun a _ => sub_nonneg.mpr (hf.output a)

theorem split_deficit (hf : Flow B r U w g κ f) :
    (∑ i, w i) - ∑ a, g a = unused B r f + excess B r f g := by
  have h : (∑ a, total B r f a) = ∑ i, ∑ d, f i d * ∑ a, net B r i d a := by
    unfold total
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [mul_sum]
  simp only [unused,excess,lost,mul_sub,mul_one,sum_sub_distrib,h,hf.budget]
  ring

lemma bounds {h : ℝ} (hf : Flow B r U w g (capacity B w h g) f) (s : B.A) :
    0 ≤ (∑ i, w i) - ∑ a, g a ∧
    bill B U f s + ((∑ i, w i) - ∑ a, g a) ≤ h := by
  constructor
  · rw [split_deficit hf]
    exact add_nonneg (lost_nn hf) (excess_nn hf)
  have he := hf.fee s
  unfold capacity at he
  linarith only [he]

theorem rigid (hf : Flow B r U w g κ f) (he : ∑ a, g a = ∑ i, w i) :
    (∀ a, total B r f a = g a) ∧ (∀ i d, f i d * lost B r i d = 0) := by
  have h0 := split_deficit hf
  have h1 : unused B r f = 0 := by linarith only [h0,he,lost_nn hf,excess_nn hf]
  have h2 : excess B r f g = 0 := by linarith only [h0,he,h1]
  constructor
  · intro a
    have hs (b) := sub_nonneg.mpr (hf.output b)
    exact sub_eq_zero.mp (le_antisymm ((single_le_sum
      (fun b _ => hs b) (mem_univ a)).trans_eq h2) (hs a))
  intro i d
  have hs (j c) := mul_nonneg (hf.nn j c) (lost0 B r j c)
  exact le_antisymm (((single_le_sum (fun c _ => hs i c) (mem_univ d)).trans
    (single_le_sum (fun j _ => sum_nonneg fun c _ => hs j c) (mem_univ i))).trans_eq h1)
    (hs i d)

variable (B r) (U) (w g κ) (f) (X p : B.A → ℝ) (M : B.V → ℝ)

def work := ∑ i, ∑ d, f i d * (M i - score B r U X p i d)
def outputGap := ∑ a, X a * (total B r f a - g a)
def chargeGap := ∑ s, p s * (κ s - bill B U f s)

variable {B r U w g κ f X p M}

lemma work_eq (hf : Flow B r U w g κ f) (X p : B.A → ℝ) (M : B.V → ℝ) :
    work B r f U X p M =
    (∑ i, w i * M i) - (∑ a, X a * total B r f a) + ∑ s, p s * bill B U f s := by
  have hh (v : B.V → Action B → B.A → ℝ) (q : B.A → ℝ) :
      (∑ i, ∑ d, f i d * ∑ a, q a * v i d a) =
        ∑ a, q a * ∑ i, ∑ d, f i d * v i d a := by
    simp only [mul_sum,mul_left_comm (f _ _) (q _)]
    rw [sum_comm (s := (univ : Finset B.A))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [work,score,mul_sub,sum_sub_distrib,← sum_mul,hf.budget]
  rw [hh (net B r) X,hh (charge B U) p]
  unfold total bill
  ring

/-- Exact decomposition, without assuming nonnegative radii or tightness. -/
theorem gap (hf : Flow B r U w g κ f) (X p : B.A → ℝ) (M : B.V → ℝ) :
    (∑ i, w i * M i) + (∑ s, κ s * p s) - ∑ a, g a * X a =
    work B r f U X p M + outputGap B r f g X + chargeGap B f U κ p := by
  rw [work_eq hf]
  simp only [outputGap,chargeGap,mul_sub,sum_sub_distrib,mul_comm (X _) (g _),
    mul_comm (p _) (κ _)]
  ring

lemma every {J : Type} [Fintype J] {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) :
    ∑ j, v j = 0 ↔ ∀ j, v j = 0 := by
  exact ⟨fun h j => le_antisymm ((single_le_sum (fun k _ => hv k) (mem_univ j)).trans_eq h)
    (hv j),fun h => sum_eq_zero fun j _ => h j⟩

theorem tight (hf : Flow B r U w g κ f) (hx : ∀ a, 0 ≤ X a) (hp : ∀ s, 0 ≤ p s)
    (hm : ∀ i d, score B r U X p i d ≤ M i) :
    (∑ i, w i * M i) + (∑ s, κ s * p s) = ∑ a, g a * X a ↔
      (∀ i d, f i d * (M i - score B r U X p i d) = 0) ∧
      (∀ a, X a * (total B r f a - g a) = 0) ∧
      (∀ s, p s * (κ s - bill B U f s) = 0) := by
  have h1 i d := mul_nonneg (hf.nn i d) (sub_nonneg.mpr (hm i d))
  have h2 a := mul_nonneg (hx a) (sub_nonneg.mpr (hf.output a))
  have h3 s := mul_nonneg (hp s) (sub_nonneg.mpr (hf.fee s))
  have h4 i := sum_nonneg (s := univ) fun d _ => h1 i d
  rw [← sub_eq_zero,gap hf,work,outputGap,chargeGap]
  simp_rw [← every (h1 _),← every h4,← every h2,← every h3]
  constructor
  · have hw := sum_nonneg (s := univ) fun i _ => h4 i
    have ho := sum_nonneg (s := univ) fun a _ => h2 a
    have hc := sum_nonneg (s := univ) fun s _ => h3 s
    intro he
    exact ⟨by linarith only [hw,ho,hc,he],by linarith only [hw,ho,hc,he],
      by linarith only [hw,ho,hc,he]⟩
  rintro ⟨h1',h2',h3'⟩
  rw [h1',h2',h3',zero_add,zero_add]

end TopKVoting.SparseAccounting
