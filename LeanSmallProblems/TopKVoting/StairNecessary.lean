module

public import LeanSmallProblems.TopKVoting.StairLevel

/-! # Two dual rows that give the exact lower bound on private mass -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.StairNecessary
open SparseBlock SparseHeights SparseOffers StairNumbers StairReports StairLevel

variable {k R p : ℕ} {δ : ℝ} {hk : 0 < k} {g : A k R → ℝ}

def ramp (k p : ℕ) (a : SparseStairs.Name k) := min (max a.val 1) (p + 1)

lemma valid (hk : 0 < k) (p : ℕ) : Row (SparseStairs.B k (cpos hk).le) true 0 p
    (fun a => ramp k p a) (fun _ => (1 : ℝ)) := by
  refine ⟨by positivity,fun a => by positivity,fun _ => by norm_num,?_,?_⟩
  · change ∀ i a, 0 < SparseStairs.key k i a → (ramp k p a : ℝ) ≤ 1 +
      if SparseStairs.key k i a < SparseStairs.key k i 0 then (p:ℝ) else 0
    intro i a _
    cases i <;> simp only [SparseStairs.key,SparseStairs.order,ramp,Fin.val_zero,
      Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> norm_cast <;> omega
  change _ → ∀ i a b, 0 < SparseStairs.key k i a →
    SparseStairs.key k i b ≤ SparseStairs.key k i a → (ramp k p a : ℝ) ≤ 1 + ramp k p b
  intro _ i a b _ hba
  have ha := a.isLt
  have hb := b.isLt
  cases i <;> simp only [SparseStairs.key,SparseStairs.order,ramp,Bool.false_eq_true,↓reduceIte]
    at hba ⊢ <;> split_ifs at hba <;> norm_cast <;> omega

lemma first (hp : 0 < p) (hp' : p ≤ 2 * k) (h : Level (B hk R) p g δ) (v : Fin R) :
    r k - δ / p ≤ group g v := by
  have hx : ramp k p (SparseStairs.last k) = p+1 := by
    unfold ramp SparseStairs.last;dsimp;omega
  have ht := h.test _ p le_rfl (extend v (ramp k p) (p+1)) (liftPay v (fun _ => 1) (p+1))
    (lifted hk v hx (fun _ => min_le_right _ _) (by push_cast;exact valid hk p))
  have hu := revenue v h.g0 (X:=ramp k p) (p+1) 1 (fun j => by unfold ramp;omega)
  have he := hu.trans ht
  change _ ≤ dot (wt k) _ + _ at he
  have hm : ∑ a, g a = W k R-δ := by rw [← mass hk]; exact h.mass
  rw [payment,hm] at he
  push_cast at he
  rw [sub_le_comm,le_div_iff₀' (by exact_mod_cast hp)]
  linarith only [he,congrArg (fun z : ℝ => p*z) (renorm hk)]

lemma second (hkp : k < p) (h : Level (B hk R) p g δ) (v : Fin R) :
    r k - c k / ((k : ℝ) + 1) ≤ group g v := by
  have hr : Row (SparseStairs.B k (cpos hk).le) true 0 (↑(k+1:ℕ))
      (fun j => SparseStairs.price k j) (fun i => SparseStairs.pay i) := by
    push_cast; exact SparseStairs.realizes k _
  have hb (j : SparseStairs.Name k) : SparseStairs.price k j ≤ k+1 := by
    have := j.isLt;unfold SparseStairs.price;omega
  have ht := h.test _ (k+1) hkp (extend v (SparseStairs.price k) (k+1))
    (liftPay v SparseStairs.pay (k+1))
    (lifted hk v (SparseStairs.end_price k) hb hr)
  have hu := revenue v h.g0 (X:=SparseStairs.price k) (k+1) 0 (fun _ => Nat.zero_le _)
  have he := hu.trans ht
  change _ ≤ dot (wt k) _ + _ at he
  have hm : ∑ a, g a = W k R-δ := by rw [← mass hk]; exact h.mass
  rw [payment,hm] at he
  simp only [SparseStairs.pay,↓reduceIte,Bool.false_eq_true,Nat.cast_zero,Nat.cast_add,
    Nat.cast_one] at he
  rw [sub_le_comm,le_div_iff₀' (by positivity)]
  linarith only [he,congrArg (fun z : ℝ => ((k:ℝ)+1)*z) (renorm hk)]

theorem lower (hp : 0 < p) (hp' : p ≤ 2 * k) (h : Level (B hk R) p g δ) (v : Fin R) :
    kept k p δ ≤ group g v := by
  unfold kept extra
  rw [sub_le_comm,le_min_iff]
  refine ⟨?_,sub_le_comm.mp (first hp hp' h v)⟩
  unfold b; split
  · exact sub_le_self _ (sum_nonneg fun _ _ => h.g0 _)
  next h' => exact sub_le_comm.mp (second (by omega) h v)

def value (k R p : ℕ) (δ : ℝ) :=
  W k R * (W k R-δ) - (W k R-3*c k) * (R * kept k p δ)

lemma wlarge (hk : 0 < k) (hR : 0 < R) : 3 * c k ≤ W k R :=
  le_mul_of_one_le_left (by have := cpos hk; positivity) (by exact_mod_cast hR)

theorem upper (hR : 0 < R) (hp : 0 < p) (hp' : p ≤ 2 * k) (h : Level (B hk R) p g δ) :
    score hk g ≤ value k R p δ := by
  have he := sum_le_sum (s:=univ) fun v _ => lower hp hp' h v
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hm : ∑ a, g a = W k R-δ := by rw [← mass hk]; exact h.mass
  rw [score_eq,hm,value]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (wlarge hk hR))) _

end TopKVoting.StairNecessary
