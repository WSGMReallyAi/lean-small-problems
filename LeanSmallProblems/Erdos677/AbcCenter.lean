module

public import LeanSmallProblems.Erdos677.CenterProbe
public import LeanSmallProblems.Erdos677.RayBudget

/-!
# 真实中心的幂差产生一个本原加法三元组

从成对乘积的二阶误差直接得到三元组的相对间隙。此文件不使用 abc。
-/

@[expose] public section
namespace Erdos677.AbcCenter
open Period RatioGap
variable {m n k x y A B a b c : ℕ}

lemma decay {u v e : ℕ} (hu : u ≤ v) (he : v ≤ u + e) (l : ℕ) :
    v ^ l * v ≤ u ^ l * v + v ^ l * (l * e) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      _ ≤ (u ^ l * v + v ^ l * (l * e)) * v := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih
      _ = u ^ l * v * v + v ^ (l+1) * (l * e) := by ring
      _ ≤ u ^ l * v * (u + e) + v ^ (l+1) * (l * e) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _
      _ = u ^ (l+1) * v + u ^ l * v * e + v ^ (l+1) * (l * e) := by ring
      _ ≤ u ^ (l+1) * v + v ^ l * v * e + v ^ (l+1) * (l * e) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right e
          (Nat.mul_le_mul_right v (Nat.pow_le_pow_left hu l))) _) _
      _ = _ := by ring

lemma pair_bound (he : prodI m k * A = prodI n k * B) :
    (B * center n k ^ k) ^ 2 * (4 * (n+1) * (n+k)) ^ k ≤
      (A * center m k ^ k) ^ 2 * (center n k ^ 2) ^ k := by
  calc
    _ ≤ (B * center n k ^ k) ^ 2 * (4 ^ k * prodI n k ^ 2) :=
      Nat.mul_le_mul_left _ (square_products n k).1
    _ = (prodI n k * B) ^ 2 * ((center n k ^ 2) ^ k * 4 ^ k) := by
      rw [← pow_mul, mul_comm 2 k, pow_mul]
      ring
    _ = A ^ 2 * (center n k ^ 2) ^ k * (4 ^ k * prodI m k ^ 2) := by rw [← he]; ring
    _ ≤ A ^ 2 * (center n k ^ 2) ^ k * (center m k ^ 2) ^ k :=
      Nat.mul_le_mul_left _ (square_products m k).2
    _ = _ := by rw [← pow_mul (center m k), mul_comm 2 k, pow_mul]; ring

lemma erase_square {u v : ℕ} (hc : 0 < c) (ha : a ≤ c) (h : c ^ 2 * u ≤ a ^ 2 * v) :
    c * u ≤ a * v := by
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    c * (c * u) = c^2 * u := by ring
    _ ≤ a^2 * v := h
    _ ≤ c * a * v := Nat.mul_le_mul_right v (by rw [sq]; exact Nat.mul_le_mul_right a ha)
    _ = _ := by ring

lemma gap (hk : 0 < k) (he : prodI m k * A = prodI n k * B)
    (hg : A * center m k ^ k < B * center n k ^ k) :
    (B * center n k ^ k - A * center m k ^ k) * center n k ^ 2 ≤
      B * center n k ^ k * (k * (k-1)^2) := by
  let v := center n k ^ 2
  let u := 4 * (n+1) * (n+k)
  have hv : 0 < v := by unfold v center; positivity
  have hh : v = u + (k-1)^2 := by
    unfold v u center
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  let c := B * center n k ^ k
  let a := A * center m k ^ k
  have h : c * u^k ≤ a * v^k := erase_square (by omega) hg.le (pair_bound he)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hv (n := k))
  change v^k * ((c-a) * v) ≤ v^k * (c * (k * (k-1)^2))
  have ht := Nat.mul_le_mul_left c (decay (by omega : u ≤ v) hh.le k)
  have hr := Nat.mul_le_mul_right v h
  have hw : a ≤ c := hg.le
  have hx : v^k * (c * v) = v^k * ((c-a)*v) + a*v^k*v := by
    rw [show a*v^k*v = v^k*(a*v) by ring, ← mul_add, ← add_mul, Nat.sub_add_cancel hw]
  linarith only [ht,hr,hx]

lemma primitive (hx : 0 < x) (hxy : x < y) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ a.Coprime b ∧
      0 < d ∧ x = a*d ∧ y = c*d := by
  let d := x.gcd y
  let a := x/d
  let c := y/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have ha : a*d = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hc : c*d = y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hlt : a < c := Nat.lt_of_mul_lt_mul_right (by rw [ha,hc]; exact hxy : a*d < c*d)
  have hp : a.Coprime c := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨a,c-a,c,d,Nat.pos_of_mul_pos_right (ha.symm ▸ hx : 0 < a*d),
    by omega, by omega, ?_, hd, ha.symm, hc.symm⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rw [← Nat.gcd_add_self_right, Nat.sub_add_cancel hlt.le]
  exact hp

end Erdos677.AbcCenter
