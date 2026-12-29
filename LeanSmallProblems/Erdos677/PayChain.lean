module

public import LeanSmallProblems.Erdos677.PayPair
public import LeanSmallProblems.Erdos677.RationalHeight

/-!
# 连续区间内的完整单格补足链

长度包含指向末端的最后一步。末端不必有后继。用共同分子在相邻两项中
累积的幂控制链长，界只含区间长度。
-/

@[expose] public section
namespace Erdos677.PayChain
open RayPairing PayPair OrderLoss

variable {x y k H n : ℕ} {f : ℕ → Cell}

theorem length (hm : x + k ≤ y) (hk : k - 1 ≤ H) (hh : y + k ≤ H * (x + 1))
    (hy : 2 * (k - 1) * (H * H) ≤ y)
    (hf : ∀ i ≤ n + 1, f i ∈ board x y k) (hd : ∀ i ≤ n, pays (f i) (f (i + 1))) :
    2 ^ n ≤ (top (f 0)) ^ n ∧ (top (f 0)) ^ n ≤ k := by
  have hb (i : ℕ) (hi : i ≤ n) := bound (hf i (by omega)) (hf (i + 1) (by omega))
    (hd i hi) hk hh
  have he (i : ℕ) (hi : i ≤ n) : top (f i) = top (f 0) := by
    have hz := hf i (by omega)
    have hw := hf 0 (by omega)
    exact aligned hz hw (separation hm hz hw ((Nat.mul_le_mul_left _
      (Nat.mul_le_mul (hb i hi) (hb 0 (by omega)))).trans hy))
  have hp (i : ℕ) (hi : i ≤ n) : top (f 0) ^ i ∣ g (f i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i ≤ n := by omega
      rw [← he i hi']
      apply growth (positive (hf i (by omega))) (hd i hi')
      rw [he i hi']
      exact ih hi'
  have ht := strict hm (hf 0 (by omega))
  refine ⟨Nat.pow_le_pow_left ht _,?_⟩
  cases n with
  | zero =>
    have := ranges (hf 0 (by omega))
    rw [pow_zero]
    omega
  | succ n =>
    have hz := hf n (by omega)
    have hw := hf (n + 1) (by omega)
    have hn : (f n).2 ≠ (f (n + 1)).2 := by
      rw [← second (f n),← second (f (n + 1)),he n (by omega),he (n + 1) (by omega)]
      exact fun h => distinct hm hz (hd n (by omega)) (Nat.mul_left_cancel (by omega) h)
    have h₁ : top (f 0) ^ (n + 1) ∣ (f n).2 := by
      rw [← second (f n),he n (by omega),pow_succ']
      exact Nat.mul_dvd_mul_left _ (hp n (by omega))
    have h₂ : top (f 0) ^ (n + 1) ∣ (f (n + 1)).2 :=
      (hp (n + 1) le_rfl).trans (Nat.gcd_dvd_left _ _)
    exact (short h₁ h₂ hn (ranges hz).2 (ranges hw).2).trans (Nat.sub_le _ _)

lemma comparable (hk : 0 < k) (hm : x + k ≤ y) (hs : budget x y k) :
    y + k ≤ 4 * k * (x + 1) := by
  apply (RationalHeight.ratio hk hm hs).trans
  nlinarith [Nat.mul_le_mul_right x hk]

theorem stop (hk : 0 < k) (hm : x + k ≤ y) (hs : budget x y k)
    (hy : 32 * k ^ 3 ≤ y) (hf : ∀ i ≤ n + 1, f i ∈ board x y k)
    (hd : ∀ i ≤ n, pays (f i) (f (i + 1))) : 2 ^ n ≤ k := by
  have h : 2 * (k - 1) * (4 * k * (4 * k)) ≤ y :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le k 1))).trans
      (by convert hy using 1; ring)
  obtain ⟨h₁,h₂⟩ := length hm (by omega) (comparable hk hm hs) h hf hd
  exact h₁.trans h₂

theorem collision (hk : 0 < k) (hm : x + k ≤ y) (he : lcmInterval y k = lcmInterval x k)
    (hy : 32 * k ^ 3 ≤ y) (hf : ∀ i, f i ∈ board x y k) : ∃ i ≤ k, ¬ pays (f i) (f (i + 1)) := by
  by_contra! h
  exact (Nat.lt_two_pow_self).not_ge (stop hk hm (necessary hk he) hy (fun i _ => hf i) h)

end Erdos677.PayChain
