module

public import LeanSmallProblems.Erdos677.JetStopping

/-!
# 在光滑起点处直接跳到两侧缺额都更小的位置

跳跃范围依赖当前共同部分。真碰撞不满足起跳前提。
-/

@[expose] public section
namespace Erdos677.JetJump
open Period Auxiliary Alignment.Sieve
open scoped Nat

variable {k x y z a B T n : ℕ}

/-- 光滑数有跨过指定门槛、但至多超出一个素因子的因子。 -/
theorem across (ht : 0 < T) (hn : T < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) :
    ∃ a, a ∣ n ∧ T < a ∧ a ≤ T * B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hu := hs p hp hd
    obtain ⟨m, hm⟩ := hd
    have hm' := Nat.pos_of_mul_pos_left (show 0 < p * m by omega)
    rcases le_or_gt m T with hl | hl
    · refine ⟨n, dvd_rfl, hn, ?_⟩
      rw [hm, mul_comm]
      exact Nat.mul_le_mul hl hu
    have hmn : m ∣ n := by rw [hm]; exact dvd_mul_left m p
    exact (ih m (by nlinarith [hp.two_le]) hl
      (fun l h e => hs l h (e.trans hmn))).imp (fun _ h => ⟨h.1.trans hmn, h.2⟩)

def cost (k : ℕ) := 2 ^ k * (k - 1)!

theorem change (hk : 0 < k) (hz : z + k ≤ 2 * (y + 1)) :
    lcmInterval z k ≤ cost k * lcmInterval y k := by
  have h₁ := Nat.le_of_dvd (prod_Ioc_pos z k) (lcmInterval_dvd_prod z k)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos _ _))
    (prod_dvd_factorial_mul_lcmInterval' hk y)
  rw [prod_Ioc_eq_prodI] at h₁ h₂
  apply (h₁.trans (prodI_le_pow z k)).trans
  apply (Nat.pow_le_pow_left hz k).trans
  rw [mul_pow, cost, mul_assoc]
  exact Nat.mul_le_mul_left _ ((pow_le_prodI y k).trans h₂)

def better (x y k z : ℕ) : Prop :=
  x + k ≤ z ∧ gap z x k < gap y x k ∧ gap x z k < gap x y k

/-- 同一早起点，晚端增加足够的共同部分时，两个缺额同时严格下降。 -/
theorem improve (hk : 0 < k) (hz : x + k ≤ z) (hzy : z + k ≤ 2 * (y + 1))
    (h : cost k * common y x k < common z x k) : better x y k z := by
  refine ⟨hz, ?_, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := common z x k)
    rw [gap_recover]
    apply (change hk hzy).trans_lt
    rw [← gap_recover y x k, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h (gap_pos _ _ _)
  have hu : common x y k < common x z k := by
    unfold common
    rw [Nat.gcd_comm (lcmInterval x k),Nat.gcd_comm (lcmInterval x k)]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (show 0 < cost k by
      unfold cost; exact Nat.mul_pos (by positivity) (Nat.factorial_pos _))) h
  apply Nat.lt_of_mul_lt_mul_left (a := common x z k)
  rw [gap_recover, ← gap_recover x y k]
  exact Nat.mul_lt_mul_of_pos_right hu (gap_pos _ _ _)

theorem at_multiple (hk : 0 < k) (hm : x + k ≤ y) (hz : x + k ≤ z)
    (hd : a ∣ x + 1) (he : a ∣ z + 1) (ha : cost k * common y x k < a)
    (hr : z ≤ y + a) : better x y k z := by
  have h := Nat.le_of_dvd (by omega : 0 < x + 1) hd
  apply improve hk hz (by omega)
  exact ha.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos z k))
    (Nat.dvd_gcd (he.trans (dvd_lcmInterval (by omega) (by omega)))
      (hd.trans (dvd_lcmInterval (by omega) (by omega)))))

/-- 距离足够时，左右两个方向都可找到严格改进。 -/
theorem jump (hk : 0 < k) (hs : ∀ p : ℕ, p.Prime → p ∣ x + 1 → p ≤ B)
    (ht : T = cost k * common y x k) (hx : T < x + 1) (hy : x + k + T * B ≤ y) :
    (∃ z, z < y ∧ y ≤ z + T * B ∧ better x y k z) ∧
    (∃ z, y < z ∧ z ≤ y + T * B ∧ better x y k z) := by
  have hp : 0 < T := by
    rw [ht, cost]
    exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
      (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))
  obtain ⟨a, hd, ha, hu⟩ := across hp hx hs
  rw [ht] at ha
  have hp' : 0 < a := Nat.pos_of_dvd_of_pos hd (by omega)
  have hr := Nat.mod_lt (y + 1) hp'
  have he := Nat.div_add_mod (y + 1) a
  have hr' : 0 < (y + 1) % a := by
    by_contra! h
    obtain ⟨_, h',_⟩ := at_multiple hk (by omega : x + k ≤ y) (by omega : x + k ≤ y)
      hd (show a ∣ y + 1 from ⟨(y + 1) / a, by omega⟩) ha (by omega)
    exact lt_irrefl _ h'
  constructor
  · refine ⟨y - (y + 1) % a, by omega, by omega, ?_⟩
    exact at_multiple hk (by omega) (by omega) hd ⟨(y + 1) / a, by omega⟩ ha (by omega)
  · refine ⟨y + a - (y + 1) % a, by omega, by omega, ?_⟩
    exact at_multiple hk (by omega) (by omega) hd ⟨(y + 1) / a + 1, by rw [mul_add, mul_one]; omega⟩
      ha (by omega)

end Erdos677.JetJump
