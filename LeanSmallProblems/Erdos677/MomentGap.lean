module

public import LeanSmallProblems.Erdos677.JointMoments

/-!
# 任意多段的平均对数间距

取 r 个两两不交的长度 k 区间，共同整数 N 整除每段最小公倍数。
保留 N 的实际大小，特别允许最右段最小公倍数整除其余各段。
见 notes/erdos677-translates.md。
-/

@[expose] public section
namespace Erdos677.MomentGap
open Finset Real ProjectionCap JointMoments
noncomputable section
variable {m n k N : ℕ} {S : Finset ℕ}

theorem raw (hs : S.Nonempty) (hk : 0 < k) (hN : 0 < N) (hm : k ≤ m)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, N ∣ lcmInterval i k) {x : ℝ} (hx : 0 ≤ x) :
    S.card * ((S.card:ℝ)-1) * (3*x^2*k^2*log N - 6*x^2*k^3) -
      (2*x^3*(k:ℝ)^3 + 2*k)*logSum S k +
      2*(3*(k:ℝ)^2*log N - (2*(k:ℝ)^3 + S.card*k)*height m k - 6*S.card*(k:ℝ)^3) ≤
      2*(S.card:ℝ)^2*(((k:ℝ)^3-k)*height m k + 12*(k:ℝ)^3) := by
  have h₁ := differences hs hk hN hg hd hx
  have h₂ := whole hs hk hN hm ha hd
  have h₃ := sum_le_card_nsmul S (fun i ↦ moment N (center N k i)) _
    (fun i hi ↦ row hk hm (ha i hi) (hd i hi))
  rw [nsmul_eq_mul] at h₃
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [joint S (center N k) N]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2*S.card)).trans_eq (by ring)

theorem balance {K R x L E W G δ : ℝ} (hk : 0 < K) (hr : 2 ≤ R) (hx : 0 ≤ x)
    (heq : R * (R - 1) * x ^ 2 = 2 * (R ^ 2 - 1))
    (hm : K * (L - 2 - δ) ≤ W) (hg : G ≤ R * (R - 1) * E) (he : E ≤ L)
    (hh : R * (R - 1) * (3 * x ^ 2 * K ^ 2 * W - 6 * x ^ 2 * K ^ 3) -
      (2 * x ^ 3 * K ^ 3 + 2 * K) * G +
      2 * (3 * K ^ 2 * W - (2 * K ^ 3 + R * K) * L - 6 * R * K ^ 3) ≤
        2 * R ^ 2 * ((K ^ 3 - K) * L + 12 * K ^ 3)) :
    L ≤ x*E + 17 + 3*R^2/(2*(R^2-1))*δ := by
  have hR : 0 < R := by linarith
  have hR' : 0 < R-1 := by linarith
  have h₁ : R*(R-1)*x^2*(3*(L-2-δ)-6-2*x*E) + 2*(L-6-3*δ-6*R) ≤ 2*R^2*(L+12) := by
    apply le_of_mul_le_mul_left _ (show 0 < K^3 by positivity)
    linear_combination hh + ((3*R*(R-1)*x^2+6)*K^2)*hm +
      (2*x^3*K^3+2*K)*hg + 2*K*R*(R-1)*he
  rw [heq] at h₁
  have h₂ := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 20*R+28 by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 4*(R^2-1) by nlinarith)
  have hn : R^2-1 ≠ 0 := by nlinarith
  have ht : 4*(R^2-1)*(3*R^2/(2*(R^2-1))*δ) = 6*R^2*δ := by
    field_simp
    ring
  linarith only [h₁,h₂,ht]

def slope (r : ℕ) : ℝ := √(2*((r:ℝ)+1)/r)

theorem slope_spec {r : ℕ} (hr : 2 ≤ r) :
    0 ≤ slope r ∧ slope r ≤ 2 ∧ r*((r:ℝ)-1)*(slope r)^2 = 2*((r:ℝ)^2-1) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have h : (slope r)^2 = 2*((r:ℝ)+1)/r := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · have h' : 2*((r:ℝ)+1)/r ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
    nlinarith
  · rw [h]
    field_simp
    ring

theorem large (hk : 0 < k) (hm : k ≤ m) :
    k * (height m k - 2) ≤ log (lcmInterval m k : ℕ) := by
  have hh := Cuts.subset_bound hk (lcmInterval_pos m k) (m := m) Subset.rfl
    (fun _ hx ↦ dvd_lcmInterval (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2)
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hh
  have he := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans (hh.trans
    (Nat.mul_le_mul_right _ ((Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k))))
  have hp := hk.trans_le hm
  have ht := lcmInterval_pos m k
  have h := log_le_log (show (0:ℝ) < (m:ℝ)^k by positivity)
    (show (m:ℝ)^k ≤ (k:ℝ)^k*lcmInterval m k by exact_mod_cast he)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  unfold height
  rw [log_div (by positivity) (by positivity)]
  linarith

def average (S : Finset ℕ) (k : ℕ) : ℝ := logSum S k / (S.card * ((S.card:ℝ)-1)) - 2

theorem sum_bound (hr : 2 ≤ S.card) (hk : 0 < k)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j) :
    average S k ≤ log (m / (k : ℝ)) := by
  have hr' : (2:ℝ) ≤ S.card := by exact_mod_cast hr
  have hp : (0:ℝ) < S.card := by linarith
  have hq : 0 < (S.card:ℝ) - 1 := by linarith
  unfold average
  rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hp hq), mul_comm, mul_assoc]
  have hb : ∀ i ∈ S, ∑ j ∈ S.erase i, height (Nat.dist i j) k ≤
      ((S.card:ℝ)-1) * height m k := by
    intro i hi
    have h : ∀ j ∈ S.erase i, height (Nat.dist i j) k ≤ height m k := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have h₁ := ha i hi
      have h₂ := ha j hj
      have h₃ := hk.trans_le (hg i hi j hj hne.symm)
      have h₄ : Nat.dist i j ≤ m := by unfold Nat.dist; omega
      exact add_le_add (log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast h₄) (by positivity))) le_rfl
    have hu := sum_le_card_nsmul _ _ _ h
    rwa [nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (by omega), Nat.cast_one] at hu
  simpa only [logSum, nsmul_eq_mul, height] using sum_le_card_nsmul _ _ _ hb


/-- 缺额 δ 可以带符号。对所有共同因子都保留真实大小。 -/
theorem with_loss {δ : ℝ} (hr : 2 ≤ S.card) (hk : 0 < k) (hm : k ≤ m) (hN : 0 < N)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, N ∣ lcmInterval i k) (hw : k * (log (m / (k : ℝ)) - δ) ≤ log N) :
    log (m / (k : ℝ)) ≤ slope S.card * average S k + 19 +
      3*(S.card:ℝ)^2/(2*((S.card:ℝ)^2-1))*δ := by
  obtain ⟨hx,hu,he⟩ := slope_spec hr
  have hr' : (2:ℝ) ≤ S.card := by exact_mod_cast hr
  have hs : S.Nonempty := card_pos.mp (by omega)
  have ht := raw hs hk hN hm ha hg hd hx
  have hw' : k * (height m k - 2 - δ) ≤ log N := by simpa [height] using hw
  have hp : (0:ℝ) < S.card := by linarith
  have hq : 0 < (S.card:ℝ) - 1 := by linarith
  have h₁ : logSum S k ≤ S.card*((S.card:ℝ)-1)*(average S k + 2) := by
    unfold average
    rw [sub_add_cancel, mul_div_cancel₀ _ (mul_pos hp hq).ne']
  have h₂ : average S k + 2 ≤ height m k :=
    add_le_add (sum_bound hr hk ha hg) le_rfl
  have h := balance (by positivity) hr' hx he hw' h₁ h₂ ht
  unfold height at h
  linarith

/-- 任意多个区间，共同整数只需足够大。平均取遍所有不同的有序对。 -/
theorem mean_gap (hr : 2 ≤ S.card) (hk : 0 < k) (hm : k ≤ m) (hN : 0 < N)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, N ∣ lcmInterval i k) (hw : k * log (m / (k : ℝ)) ≤ log N) :
    log (m / (k : ℝ)) ≤ slope S.card * average S k + 19 := by
  have h := with_loss (δ := 0) hr hk hm hN ha hg hd (by simpa using hw)
  simpa using h

theorem simultaneous (hr : 2 ≤ S.card) (hk : 0 < k) (hm : k ≤ m)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, lcmInterval m k ∣ lcmInterval i k) :
    log (m / (k : ℝ)) ≤ slope S.card * average S k + 19 := by
  apply mean_gap hr hk hm (lcmInterval_pos m k) ha hg hd
  simpa [height] using large hk hm

theorem gap (hk : 0 < k) (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k) :
    log (m / (k : ℝ)) ≤ √3 * log (((m - n : ℕ) : ℝ) / k) + 19 := by
  have hne : m ≠ n := by omega
  have hc : ({m,n} : Finset ℕ).card = 2 := by simp [hne]
  have h₁ : ∀ a ∈ ({m,n} : Finset ℕ), a ≤ m := by simp; omega
  have h₂ : ∀ i ∈ ({m,n} : Finset ℕ), ∀ j ∈ ({m,n} : Finset ℕ), i ≠ j → k ≤ Nat.dist i j := by
    simp only [mem_insert, mem_singleton]
    rintro i (rfl|rfl) j (rfl|rfl) h <;> unfold Nat.dist <;> omega
  have h₃ : ∀ i ∈ ({m,n} : Finset ℕ), lcmInterval m k ∣ lcmInterval i k := by simp [hd]
  have h := simultaneous hc.ge hk (by omega : k ≤ m) h₁ h₂ h₃
  have he : slope 2 = √3 := by norm_num [slope]
  have hav : average {m,n} k = log (((m-n:ℕ) : ℝ) / k) := by
    unfold average logSum
    rw [hc, sum_insert (by simp [hne]), sum_singleton]
    simp [hne, Ne.symm hne, Nat.dist_eq_sub_of_le (show n ≤ m by omega),
      Nat.dist_eq_sub_of_le_right (show n ≤ m by omega), height]
    ring
  rwa [hc, he, hav] at h


/-- 每对分别选半径，在每个不同间距上都保留倒数平方项。 -/
theorem local_radius {T : ℝ} (hk : 0 < k) (hN : 0 < N) (ht : 0 ≤ T)
    (hw : k * (T + 2) ≤ log N) (hg : k ≤ Nat.dist m n)
    (hn : N ∣ lcmInterval n k) (hm : N ∣ lcmInterval m k) :
    (k:ℝ)^3 * (T^3 / (height (Nat.dist m n) k)^2) - 2*k*height (Nat.dist m n) k ≤
      moment N (fun p ↦ center N k n p - center N k m p) := by
  let E := height (Nat.dist m n) k
  have he : 0 < E := by
    have h := log_nonneg ((one_le_div (by positivity : (0:ℝ) < k)).mpr
      (show (k:ℝ) ≤ Nat.dist m n by exact_mod_cast hg))
    unfold E height
    linarith
  let x := T/E
  have hx : 0 ≤ x := div_nonneg ht he.le
  have h₁ : x * E = T := div_mul_cancel₀ T he.ne'
  have h₂ : T^3 / E^2 = T*x^2 := by unfold x; field_simp
  refine le_trans ?_ (diff hk hN hg hn hm hx)
  change (k:ℝ)^3*(T^3/E^2) - 2*k*E ≤ 3*x^2*k^2*log N -
    (2*x^3*(k:ℝ)^3 + 2*k)*E - 6*x^2*k^3
  rw [h₂]
  linear_combination 3*x^2*(k:ℝ)^2*hw + 2*x^2*(k:ℝ)^3*h₁

def inverseSum (S : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, 1 / (height (Nat.dist i j) k)^2

theorem reciprocal (hr : 2 ≤ S.card) (hk : 0 < k) (hm : k ≤ m) (hN : 0 < N)
    (ha : ∀ a ∈ S, a ≤ m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, N ∣ lcmInterval i k) {T : ℝ} (ht : 0 ≤ T) (hw : k * (T + 2) ≤ log N) :
    T^3 * inverseSum S k / 2 + 3 * (log N / k) ≤
      (S.card:ℝ)^2 * (height m k + 12) + 2*height m k + 6*S.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h₁ := sum_le_sum (s := S) fun i hi ↦ sum_le_sum (s := S.erase i) fun j hj ↦
    local_radius hk hN ht hw (hg i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      (hd j (mem_erase.mp hj).2) (hd i hi)
  have he : (k:ℝ)^3 * T^3 * inverseSum S k - 2*k*logSum S k ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, moment N (fun p ↦ center N k j p - center N k i p) := by
    refine le_trans (le_of_eq ?_) h₁
    unfold inverseSum logSum
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h₂ := whole hs hk hN hm ha hd
  have h₃ := sum_le_card_nsmul S (fun i ↦ moment N (center N k i)) _
    (fun i hi ↦ row hk hm (ha i hi) (hd i hi))
  rw [nsmul_eq_mul] at h₃
  have h₄ := add_le_add he (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
  rw [joint S (center N k) N] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hr' : (2:ℝ) ≤ S.card := by exact_mod_cast hr
  have h₆ := sum_bound hr hk ha hg
  unfold average at h₆
  rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos (by linarith) (by linarith))] at h₆
  change logSum S k ≤ height m k * _ at h₆
  have h₇ : (k:ℝ) * (log N / k) = log N := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*k^3 by positivity)
  linear_combination h₅ + 2*(k:ℝ)*h₆ + 6*(k:ℝ)^2*h₇

end
end Erdos677.MomentGap
