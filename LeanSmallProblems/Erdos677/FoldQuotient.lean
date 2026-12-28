module

public import LeanSmallProblems.Erdos677.ShiftSpec

/-!
# 四个端点的商与逐层消去

两段命中次数相等是二阶差分为零。中间数位使不为零的差分在放大模数后
仍不为零。这里的模数和放大倍数都无需是素数幂。
-/

@[expose] public section
namespace Erdos677.FoldQuotient
open Finset ShiftPulse ShiftPeak ShiftBinary
variable {n d k q p j : ℕ}

def balanced (n k d q : ℕ) :=
  (n + d + k) / q + n / q = (n + k) / q + (n + d) / q

def middle (k d q p : ℕ) :=
  ∃ m, p = 2 * m + 1 ∧ k / q % p = m ∧ d / q % p = m

lemma bounds (n k : ℕ) (hq : 0 < q) :
    n / q + k / q ≤ (n + k) / q ∧ (n + k) / q ≤ n / q + k / q + 1 := by
  rw [Nat.add_div hq]
  split <;> omega

theorem corners (hq : 0 < q) (h : ¬ balanced n k d q) :
    (n + d + k) / q = n / q + k / q + d / q + 1 ∧
      ∃ i ≤ 1, (n + k) / q = n / q + k / q + i ∧ (n + d) / q = n / q + d / q + i := by
  have h₁ := bounds n k hq
  have h₂ := bounds n d hq
  have h₃ := bounds (n + d) k hq
  have h₄ := bounds (n + k) d hq
  rw [add_right_comm n k d] at h₄
  unfold balanced at h
  refine ⟨by omega, (n + k) / q - (n / q + k / q), by omega, by omega, by omega⟩

private lemma shift (U i T : ℕ) {m : ℕ} (hp : 0 < p) (h : T % p = m) :
    (U + T + i) / p = (U + m + i) / p + T / p := by
  have eq := Nat.mod_add_div T p
  rw [h] at eq
  rw [show U + T + i = U + m + i + p * (T / p) by omega, Nat.add_mul_div_left _ _ hp]

theorem descend (hq : 0 < q) (hc : middle k d q p) (h : balanced n k d (q * p)) :
    balanced n k d q := by
  by_contra hn
  obtain ⟨m,hm,hk,hd⟩ := hc
  have hp : 0 < p := by omega
  obtain ⟨hb,i,_,ha,hv⟩ := corners hq hn
  have hk' := Nat.mod_add_div (k / q) p
  have hd' := Nat.mod_add_div (d / q) p
  have H : n / q + k / q + d / q + 1 = n / q + p * (k / q / p + d / q / p + 1) := by
    rw [mul_add,mul_add,mul_one]
    omega
  unfold balanced at h
  simp only [← Nat.div_div_eq_div_mul] at h
  rw [hb,ha,hv,H,Nat.add_mul_div_left _ _ hp,shift _ _ _ hp hk,shift _ _ _ hp hd] at h
  omega

theorem zero : balanced n k d q ↔ cnt n k q = cnt (n+d) k q := by
  have h : n / q ≤ (n+k) / q := Nat.div_le_div_right (by omega)
  have h' : (n+d) / q ≤ (n+d+k) / q := Nat.div_le_div_right (by omega)
  unfold balanced cnt
  omega

theorem silent : balanced n k d q ↔ diff n k d q = 0 := by
  rw [zero,diff]
  omega

/-- 不平衡时，两个中间端点的商差恰由长度和位移的商决定。 -/
theorem tie (hq : 0 < q) (h : ¬ balanced n k d q) :
    (n + k) / q = (n + d) / q ↔ k / q = d / q := by
  obtain ⟨_,i,_,ha,hb⟩ := corners hq h
  omega

theorem quotient_congr {a b : ℕ} (he : a ≡ b [MOD q]) (hq : 0 < q) (k d : ℕ) :
    (a + k) / q = (a + d) / q ↔ (b + k) / q = (b + d) / q := by
  unfold Nat.ModEq at he
  simp only [Nat.add_div hq,he]
  omega

theorem coarsen {a b r : ℕ} (hd : q ∣ r) (h : a / q = b / q) :
    a / r = b / r := by
  obtain ⟨t,rfl⟩ := hd
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,h]

/-- 两个高层相等迫使中间端点落在不同的半周期。 -/
theorem split_half {u : ℕ} (hk : u ≤ k) (hl : k < 2 * u) (hd : d ≤ 2 * u)
    (h₁ : balanced n k d (2 * u)) (h₂ : balanced n k d (2 * (2 * u))) :
    (n + k) / u ≠ (n + d) / u := by
  intro he
  have hu : 0 < u := by omega
  have h₃ : n / u + 1 ≤ (n + k) / u := by
    rw [← Nat.add_div_right _ hu]
    exact Nat.div_le_div_right (by omega)
  have h₄ : (n + d) / u + 1 ≤ (n + d + k) / u := by
    rw [← Nat.add_div_right _ hu]
    exact Nat.div_le_div_right (by omega)
  have h₅ : (n + d + k) / u ≤ n / u + 4 := by
    rw [← Nat.add_mul_div_right _ _ hu]
    exact Nat.div_le_div_right (by omega)
  unfold balanced at h₁ h₂
  rw [mul_comm 2 u] at h₁ h₂
  rw [mul_comm 2 (u * 2)] at h₂
  simp only [← Nat.div_div_eq_div_mul] at h₁ h₂
  omega

theorem split_low (hk : 0 < k) (hd : d ≤ top k) (hq : q ∣ 2 ^ Nat.log 2 k)
    (he : agree n k d 2) : (n + k) / q ≠ (n + d) / q := by
  have h₁ := (span hk).1
  have h₂ : k < 2 ^ (Nat.log 2 k + 1 + 1) := by rw [pow_succ,← top]; omega
  have h₃ := zero.mpr (balance Nat.prime_two hk h₁ he)
  have h₄ := zero.mpr (balance Nat.prime_two hk h₂ he)
  unfold top at h₁ hd h₃
  rw [pow_succ,pow_succ,mul_comm _ 2,mul_comm _ 2] at h₄
  rw [pow_succ,mul_comm] at h₁ hd h₃
  exact fun h => split_half (Nat.pow_le_of_le_log hk.ne' le_rfl) h₁ hd h₃ h₄ (coarsen hq h)

lemma cross {a b Q : ℕ} (hq : 0 < q) (hv : q ∣ Q) (hb : b ≤ Q)
    (h : (n + a) / q < (n + b) / q) : ∃ m, m ≡ n [MOD q] ∧ m + a < Q ∧ Q ≤ m + b := by
  let x := ((n + a) / q + 1) * q
  have hl : n + a < x := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hu : x ≤ n + b := (Nat.le_div_iff_mul_le hq).mp h
  let m := n + Q - x
  have hm : m + x = n + Q := by unfold m; omega
  refine ⟨m,?_,by omega,by omega⟩
  have he : m + x ≡ n + Q [MOD q] := hm ▸ Nat.ModEq.refl _
  unfold Nat.ModEq at he ⊢
  rwa [Nat.add_mod,Nat.add_mod n Q,Nat.mod_eq_zero_of_dvd hv,
    Nat.mod_eq_zero_of_dvd (show q ∣ x from dvd_mul_left _ _),add_zero,add_zero,
    Nat.mod_mod,Nat.mod_mod] at he

theorem realize (hk : 0 < k) (hd : d ≤ top k) (hq : q ∣ 2 ^ Nat.log 2 k)
    (he : (n + k) / q ≠ (n + d) / q) :
    ∃ m, m ≡ n [MOD q] ∧ agree m k d 2 := by
  have ht := (span hk).1
  have hv : q ∣ top k := hq.trans (pow_dvd_pow 2 (Nat.le_succ _))
  have hq' := Nat.pos_of_dvd_of_pos hv (show 0 < top k by omega)
  rcases lt_or_gt_of_ne he with h|h
  · obtain ⟨m,hm,h₁,h₂⟩ := cross hq' hv hd h
    have hl : 2 ^ Nat.log 2 k ≤ k := Nat.pow_le_of_le_log hk.ne' le_rfl
    refine ⟨m,hm,(witness Nat.prime_two hk).mpr ⟨Nat.log 2 k,
      ⟨low _ (by positivity) hl,ShiftChoice.before h₁⟩,low _ (by positivity) hl,?_⟩⟩
    have hy : m + d ≡ m + d - top k [MOD top k] := by
      rw [show m + d = m + d - top k + top k by omega]
      simp [Nat.ModEq]
    exact (ShiftPeak.congr hy (by omega) _).trans (ShiftChoice.before (by omega))
  · obtain ⟨m,hm,h₁,h₂⟩ := cross hq' hv ht.le h
    have good (x : ℕ) (h₁ : x < top k) (h₂ : top k ≤ x + k) :
        atLevel x k 2 (Nat.log 2 k + 1) := by
      refine ⟨ShiftChoice.inside h₁ h₂,ShiftChoice.before ?_⟩
      rw [pow_succ,← top]
      omega
    exact ⟨m,hm,(witness Nat.prime_two hk).mpr ⟨_,good m (by omega) h₂,
      good _ h₁ (by omega)⟩⟩

theorem projection (hk : 0 < k) (hd : d ≤ top k) (hq : q ∣ 2 ^ Nat.log 2 k) :
    (∃ m, m ≡ n [MOD q] ∧ agree m k d 2) ↔ (n + k) / q ≠ (n + d) / q := by
  refine ⟨?_,realize hk hd hq⟩
  rintro ⟨m,hm,he⟩ h
  exact split_low hk hd hq he ((quotient_congr hm (Nat.pos_of_dvd_of_pos hq (by positivity))
    k d).mpr h)

end Erdos677.FoldQuotient
