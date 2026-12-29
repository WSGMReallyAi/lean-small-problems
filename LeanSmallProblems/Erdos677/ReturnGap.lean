module

public import LeanSmallProblems.Erdos677.RelayJoin
public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# 任意指定余数类中，下一次不相交覆盖可以任意晚

若左端点有大素数幂，覆盖将给出一条整数比例关系。
用另一端点的全部素数幂控制这条比例的分子。
-/

@[expose] public section
namespace Erdos677.ReturnGap
open Finset

variable {k x y u v j R Q : ℕ}

/-- 左端点配到晚段的第 j 项时，右端点的每个素数幂都整除一个小正差。 -/
theorem opposite (hk : 2 ≤ k) (hv : u < v) (hj : 1 ≤ j) (hj' : j ≤ k)
    (hr : v * (x + 1) = u * (y + j)) (hc : x + k ∣ lcmInterval y k) :
    x + k ∣ Nat.lcmUpto ((u + v) * k) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hq
  by_cases he : e = 0
  · simp [he]
  obtain ⟨z,hz,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero he) (hq.trans hc)
  rw [mem_Ioc] at hz
  have h₁ : u * z < v * (x+k) := by
    have h := Nat.mul_le_mul_left u (by omega : z + 1 ≤ y + j + k)
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
    rw [hs] at h ⊢
    nlinarith only [hv,h,hr,Nat.mul_le_mul_right s hv.le]
  have h₂ : v * (x+k) - u * z ≤ (u+v) * k := by
    apply Nat.sub_le_of_le_add
    nlinarith only [hr,Nat.mul_le_mul_left u (by omega : y+j ≤ z+k),Nat.zero_le v]
  exact Cross.upto (Nat.pos_of_ne_zero (pow_ne_zero e hp.ne_zero))
    ((Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
      (Nat.dvd_sub (dvd_mul_of_dvd_right hq v) (dvd_mul_of_dvd_right hd u))).trans h₂)

theorem delay (hk : 2 ≤ k) (hx : x + 1 = u * R)
    (hy : x + k ≤ y) (hc : lcmInterval x k ∣ lcmInterval y k) (hp : Nat.Prime R) :
    ∃ v, u < v ∧ v * R ≤ y + k ∧ x + k ∣ Nat.lcmUpto ((u+v) * k) := by
  have ht : R ∣ lcmInterval y k :=
    ((show R ∣ x+1 by rw [hx]; exact dvd_mul_left _ _).trans
      (dvd_lcmInterval (by omega) (by omega))).trans hc
  obtain ⟨z,hz,hz'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (show R^1 ∣ lcmInterval y k by simpa using ht)
  rw [pow_one] at hz'
  rw [mem_Ioc] at hz
  obtain ⟨v,hv⟩ := hz'
  rw [mul_comm] at hv
  have hl : u < v := lt_of_mul_lt_mul_right'
    (show u * R < v * R by omega)
  refine ⟨v,hl,by omega,opposite hk hl (j := z - y) (by omega) (by omega) ?_
    ((dvd_lcmInterval (by omega) (by omega)).trans hc)⟩
  rw [hx, Nat.add_sub_of_le hz.1.le,hv,mul_left_comm]

/-- T 可在选择 x 前任意给定。对这个 x 的所有覆盖同时成立。 -/
theorem far (hk : 2 ≤ k) (hQ : 0 < Q) (a N T : ℕ) :
    ∃ x, N ≤ x ∧ x ≡ a [MOD Q] ∧
      ∀ y, x + k ≤ y → lcmInterval x k ∣ lcmInterval y k → T * (x + k) < y := by
  let u := a + 1
  let V := T * (u + k) + k
  let U := Nat.lcmUpto ((u+V) * k)
  obtain ⟨R,hp,hl,he⟩ := Nat.exists_prime_gt_modEq_one (N + U + 1) hQ.ne'
  let x := u * R - 1
  have hu : 0 < u := Nat.succ_pos _
  have hr : R ≤ u * R := Nat.le_mul_of_pos_left _ hu
  have hx : x + 1 = u * R := by unfold x; omega
  have ha : x ≡ a [MOD Q] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [hx]
    simpa [u] using he.mul_left u
  refine ⟨x,by omega,ha,fun y hy hc => ?_⟩
  obtain ⟨v,_,hv,hd⟩ := delay hk hx hy hc hp
  by_contra! hn
  have hh : x + k ≤ (u + k) * R := by
    rw [add_mul]
    have := Nat.le_mul_of_pos_right k hp.pos
    omega
  have ht : v ≤ V := by
    apply le_of_mul_le_mul_right _ hp.pos
    calc
      _ ≤ _ := hv
      _ ≤ T * (x+k) + k := by omega
      _ ≤ T * ((u+k)*R) + k * R :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hh) (Nat.le_mul_of_pos_right _ hp.pos)
      _ = V * R := by unfold V; ring
  have hd' : x + k ∣ U := hd.trans (Nat.lcmUpto_dvd_lcmUpto
    (Nat.mul_le_mul_right k (Nat.add_le_add_left ht u)))
  have := Nat.le_of_dvd (show 0 < U from Nat.lcmUpto_pos _) hd'
  omega

end Erdos677.ReturnGap
