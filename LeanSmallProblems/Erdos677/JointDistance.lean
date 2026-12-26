module

public import LeanSmallProblems.Erdos677.DirectionDistance
public import LeanSmallProblems.Erdos677.SieveHeight

/-!
# 任意非负方向的统一分离界

所有方向共用同一个充分大长度门槛。系数可随长度和两个起点一起改变。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Filter

variable {m n k a v r s t : ℕ}

private theorem interval_bound (hk : 0 < k) (ha : 0 < a)
    (hd : lcmInterval m k ∣ lcmInterval v (a * k)) :
    m + 1 ≤ k * (12 * (v / (a*k) + 2)) ^ a := by
  let B := v / (a*k) + 2
  have hp : 0 < a*k := Nat.mul_pos ha hk
  have hu : v + a*k ≤ B*(a*k) := by
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (v/(a*k)))
    rw [Nat.succ_eq_add_one,add_mul,one_mul] at hh
    unfold B
    rw [add_mul]
    omega
  have ht := binomial_rate (le_refl (a*k)) hu (Nat.le_add_left_of_le (by decide : 1 ≤ 2))
  have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _)
    (Nat.choose_pos (Nat.le_add_left (a*k) v))) (hd.trans (interval_dvd _ _))
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply (lower m hk).trans
  rw [mul_pow,← pow_mul]
  apply Nat.mul_le_mul_left
  apply hl.trans
  apply (Nat.mul_le_mul (lcmUpto_le_four_pow _) ht).trans
  rw [← mul_pow]
  change _ ≤ (12*B)^(a*k)
  rw [← mul_assoc]
  exact le_rfl

/-- 一次性控制任意方向距离，含精确对齐的情况。 -/
theorem linear_form (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ha : 0 < s + t) :
    m + 1 ≤ k * (12 * (Nat.dist (t*m) (s*n) / ((s+t)*k) + 2)) ^ (s+t) := by
  rcases distance hk hm hd ha with h|⟨v,hv,h⟩
  · rw [pow_mul] at h
    apply h.trans
    apply Nat.mul_le_mul (Nat.sub_le _ _)
    apply (Nat.pow_le_pow_right (by decide : 0 < 4^2) (Nat.le_add_right s t)).trans
    exact Nat.pow_le_pow_left (le_trans (by decide : 4^2 ≤ 12*2)
      (Nat.mul_le_mul_left 12 (Nat.le_add_left _ _))) _
  apply (interval_bound (by omega) ha h).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.div_le_div_right hv) _)) _)

/-- 任取更长右段、任取非零非负方向，长度门槛与所有这些参数无关。 -/
theorem all_forms :
    ∀ᶠ k : ℕ in atTop, ∀ m n r : ℕ, n + k ≤ m → k ≤ r →
      lcmInterval m r ∣ lcmInterval n k →
      ∀ s t : ℕ, 0 < s + t →
        k * (Nat.log 256 k) ^ 2 * ((s+t)*k) ^ (s+t) <
          64 * (12 * (Nat.dist (t*m) (s*n) + 2*((s+t)*k))) ^ (s+t) := by
  filter_upwards [uniform,eventually_ge_atTop 2] with k hg hk
  intro m n r hm hr hd s t ha
  have he := Packets.prefix_dvd hr hd
  have hl := hg m n hm he
  have hf := linear_form hk hm he ha
  let a := s+t
  let d := Nat.dist (t*m) (s*n)
  let B := 12 * (d / (a*k) + 2)
  have hp : 0 < a*k := Nat.mul_pos ha (by omega)
  have hu : k * (Nat.log 256 k)^2 < 64 * B^a := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    rw [mul_pow] at hl
    change m+1 ≤ k * B^a at hf
    nlinarith only [hl,hf,show k ≤ m by omega]
  have hb : B * (a*k) ≤ 12 * (d+2*(a*k)) := by
    unfold B
    rw [mul_assoc,add_mul,mul_comm (d/(a*k))]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  apply (Nat.mul_lt_mul_of_pos_right hu (pow_pos hp a)).trans_le
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

/-- 把间距单列出来，不使用平方根或实对数。 -/
theorem separation :
    ∀ᶠ k : ℕ in atTop, ∀ m n r : ℕ, n + k ≤ m → k ≤ r →
      lcmInterval m r ∣ lcmInterval n k →
      k ^ 3 * (Nat.log 256 k) ^ 2 < 2304 * (m - n + 4*k) ^ 2 := by
  filter_upwards [all_forms] with k hg
  intro m n r hm hr hd
  have h := hg m n r hm hr hd 1 1 (by decide)
  rw [one_mul,one_mul,show Nat.dist m n = m-n by unfold Nat.dist; omega] at h
  norm_num at h
  linarith only [h]

end Erdos677.Alignment.Sieve
