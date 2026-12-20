module

public import LeanSmallProblems.Erdos677.Lift

/-!
# Erdős 677 的正反窗口与素数幂排除条件
-/

@[expose] public section
namespace Erdos677.Lift
open Finset Diagonal Recurrence Reflect

/-- 任意平移的等长子段，位置差为奇数时可用。 -/
theorem gap_window {m n k a b l D : ℕ} (hd : m + a = n + b + D)
    (ha : a + l ≤ k) (hb : b + l ≤ k) (ho : Odd (a + b)) :
    window m n k D (n + b) l := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  rw [Nat.odd_iff] at ho
  refine ⟨a + (y - (n + b) - 1), by omega, y - n - 1, by omega, by omega,
    Or.inl ⟨by omega, ?_⟩⟩
  rw [Nat.odd_iff]
  omega

/-- 反向配对时允许两段的起点偏移不同。 -/
theorem sum_window {m n k a b l S : ℕ} (hs : S = m + n + a + b + l + 1)
    (ha : a + l ≤ k) (hb : b + l ≤ k) (ho : Odd (a + b + l)) :
    window m n k S (n + b) l := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  rw [Nat.odd_iff] at ho
  refine ⟨S - y - m - 1, by omega, y - n - 1, by omega, by omega,
    Or.inr ⟨by omega, ?_⟩⟩
  rw [Nat.even_iff]
  omega

private lemma clash {u v H : ℕ} (hu : H < u ^ 2) (hv : H < v ^ 2) (h : u * v ≤ H) :
    False := by
  rw [sq] at hu hv
  rcases le_total u v with hl | hl
  · exact hu.not_ge ((Nat.mul_le_mul_left _ hl).trans h)
  · exact hv.not_ge ((Nat.mul_le_mul_right _ hl).trans h)

/-- 间距的两个邻项分别有超界的素数幂时排除相等。 -/
theorem exclude_gap {m n k d p q e f : ℕ} (hm : m = n + d) (hk : 2 ≤ k) (hd : k ≤ d)
    (hp : p.Prime) (hq : q.Prime) (h₁ : p ^ e ∣ d - 1) (h₂ : q ^ f ∣ d + 1)
    (hu : large k (H m n k) p e) (hv : large k (H m n k) q f) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hw : window m n k (d - 1) (n + 1) (k - 1) :=
    gap_window (a := 0) (by omega) (by omega) (by omega) (by simp)
  have hw' : window m n k (d + 1) n (k - 1) :=
    gap_window (a := 1) (b := 0) (by omega) (by omega) (by omega) (by simp)
  exact clash (residual_large hk (by omega) he hw hp (by omega) h₁ hu)
    (residual_large hk (by omega) he hw' hq (by omega) h₂ hv) (small_product hm hk hd he)

theorem sum_product {m n k X : ℕ} (hx : X = m + n + k + 1) (hk : 2 ≤ k)
    (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    residual (X - 1) n (k - 1) * residual (X + 1) (n + 1) (k - 1) ≤ H m n k := by
  have hd : k < m - n := by
    by_contra! h
    rw [show m = n + k by omega] at he
    exact erdos_677_boundary k (by omega) n he
  have hk' : 3 ≤ k := by
    by_contra! h
    rw [show k = 2 by omega] at he
    exact erdos_677_k_two m n (by omega) he
  let L := Nat.lcmUpto k
  have hl : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos _)
    (by unfold L; rw [← lcmInterval_zero_eq_lcmUpto]; exact dvd_lcmInterval (by omega) (by omega))
  have h₄ : 4 ≤ L := by
    have h₂ : 2 ∣ L := by
      unfold L
      rw [← lcmInterval_zero_eq_lcmUpto]
      exact dvd_lcmInterval (by omega) (by omega)
    omega
  let u := residual (X - 1) n (k - 1)
  let v := residual (X + 1) (n + 1) (k - 1)
  have hg : u.gcd v ≤ 2 := by
    have ht := Nat.dvd_sub ((Nat.gcd_dvd_right u v).trans (residual_dvd _ _ _))
      ((Nat.gcd_dvd_left u v).trans (residual_dvd _ _ _))
    rw [show X + 1 - (X - 1) = 2 by omega] at ht
    exact Nat.le_of_dvd (by decide) ht
  have hP : 0 < pivot X (m - n) n k := Nat.pos_of_dvd_of_pos (pivot_dvd _ _ _ _) (by omega)
  have ht : u.lcm v ≤ 2 * k * L * X :=
    (Nat.le_mul_of_pos_left _ hP).trans (sum_bound (by omega : m = n + (m - n))
      hx hk hd le_rfl he.dvd).le
  calc
    u * v = u.gcd v * u.lcm v := (Nat.gcd_mul_lcm _ _).symm
    _ ≤ 2 * (2 * k * L * X) := Nat.mul_le_mul hg ht
    _ = 4 * k * L * X := by ring
    _ ≤ L * L * L * (m + n + 2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₄ hl)) (by omega)
    _ = H m n k := by unfold H L; ring

/-- 偶数长度的反对角线有相同的素数幂排除条件。 -/
theorem exclude_sum_power {m n k X p q e f : ℕ} (hx : X = m + n + k + 1)
    (hk : 2 ≤ k) (heven : Even k) (hm : n + k ≤ m)
    (hp : p.Prime) (hq : q.Prime) (h₁ : p ^ e ∣ X - 1) (h₂ : q ^ f ∣ X + 1)
    (hu : large k (H m n k) p e) (hv : large k (H m n k) q f) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  rw [Nat.even_iff] at heven
  have hw : window m n k (X - 1) n (k - 1) :=
    sum_window (a := 0) (b := 0) (by omega) (by omega) (by omega) (by rw [Nat.odd_iff]; omega)
  have hw' : window m n k (X + 1) (n + 1) (k - 1) :=
    sum_window (a := 1) (by omega) (by omega) (by omega) (by rw [Nat.odd_iff]; omega)
  exact clash (residual_large hk hm he hw hp (by omega) h₁ hu)
    (residual_large hk hm he hw' hq (by omega) h₂ hv) (sum_product hx hk hm he)

/-- 两邻项各自除去一个素数幂后，剩余部分的统一上界 C 控制高度。 -/
theorem cofactor_height {m n k d X Y C p q e f : ℕ}
    (hx : X = m + n + k + 1) (hm : m = n + d) (hk : 2 ≤ k) (hd : k ≤ d)
    (hY : Y = d ∨ (Y = X ∧ Even k)) (hp : p.Prime) (hq : q.Prime)
    (h₁ : p ^ e ∣ Y - 1) (h₂ : q ^ f ∣ Y + 1)
    (hc : Y - 1 ≤ C * p ^ e) (hc' : Y + 1 ≤ C * q ^ f)
    (he : lcmInterval m k = lcmInterval n k) :
    let Z := if Y = d then 2 * Nat.lcmUpto k * k else 1
    X ≤ 32 * Z ^ 2 * C ^ 2 * (Nat.lcmUpto k) ^ 9 := by
  let L := Nat.lcmUpto k
  let Z := if Y = d then 2 * L * k else 1
  have hz : X ≤ Z * Y := by
    unfold Z
    split
    · rename_i h
      rw [h,hx]
      exact height_gap hm (by omega) hd le_rfl he.dvd
    · rw [one_mul]; omega
  have hh : ¬(large k (H m n k) p e ∧ large k (H m n k) q f) := by
    rintro ⟨hu,hv⟩
    rcases hY with rfl | ⟨rfl,hk'⟩
    · exact exclude_gap hm hk hd hp hq h₁ h₂ hu hv he
    · exact exclude_sum_power hx hk hk' (by omega) hp hq h₁ h₂ hu hv he
  have hl : 0 < L := Nat.lcmUpto_pos _
  have hu : 0 < L * ceiling k := by unfold ceiling; positivity
  have bound {a b : ℕ} (h : ¬ large k (H m n k) a b) (hc : Y - 1 ≤ C * a ^ b) :
      X ≤ 32 * Z ^ 2 * C ^ 2 * L ^ 9 := by
    have hpow : (a ^ b) ^ 2 ≤ (L * ceiling k) ^ 2 * H m n k := by
      by_contra! ht
      exact h ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos hu 2)) ht,
        Or.inr (Or.inr ht)⟩
    have hH : H m n k ≤ L ^ 3 * (2 * X) := Nat.mul_le_mul_left _ (by omega)
    have hX : X ≤ Z * (2 * (C * a ^ b)) :=
      hz.trans (Nat.mul_le_mul_left _ (by omega))
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < X)
    calc
      X * X = X ^ 2 := (sq _).symm
      _ ≤ (Z * (2 * (C * a ^ b))) ^ 2 := Nat.pow_le_pow_left hX _
      _ = (2 * Z * C) ^ 2 * (a ^ b) ^ 2 := by ring
      _ ≤ (2 * Z * C) ^ 2 * ((L * ceiling k) ^ 2 * (L ^ 3 * (2 * X))) :=
        Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul_left _ hH))
      _ = _ := by unfold ceiling L; ring
  by_cases h : large k (H m n k) p e
  · exact bound (fun h' ↦ hh ⟨h,h'⟩) ((Nat.sub_le Y 1).trans ((Nat.le_add_right _ _).trans hc'))
  · exact bound h hc

end Erdos677.Lift
