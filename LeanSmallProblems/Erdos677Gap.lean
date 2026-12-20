module

public import LeanSmallProblems.Erdos677Strip

/-!
# Erdős 677 的间距两邻项

若 d - 1 和 d + 1 各有一个越过平方界的素因子，则排除最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.Recurrence
open Diagonal

private lemma outside {m n k D p y l : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hy : n ≤ y) (hl : y + l ≤ n + k) (hp : p.Prime) (hd : p ∣ D)
    (hb : (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) < p ^ 2) : p ∣ residual D y l := by
  rw [← factor D y l] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have h₁ : p ∣ lcmInterval y l := h.trans (Nat.gcd_dvd_right _ _)
    have h₂ : lcmInterval y l ∣ lcmInterval n k := by
      apply Finset.lcm_dvd
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_Ioc.mp hx
      change x ∣ _
      exact dvd_lcmInterval (by omega) (by omega)
    have h₃ : p ^ 1 ∣ lcmInterval m k := by rw [he,pow_one]; exact h₁.trans h₂
    have hh := Cross.power_square hk hm he hp (by decide : 0 < 1) h₃
    rw [pow_one] at hh
    exact (hb.not_ge hh).elim
  · exact h

private lemma small_product {m n k d : ℕ} (hm : m = n + d) (hk : 2 ≤ k) (hd : k ≤ d)
    (he : lcmInterval m k = lcmInterval n k) :
    residual (d - 1) (n + 1) (k - 1) * residual (d + 1) n (k - 1) ≤
      (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) := by
  have hl : k ≤ Nat.lcmUpto k := Nat.le_of_dvd (Nat.lcmUpto_pos _)
    (by rw [← lcmInterval_zero_eq_lcmUpto]; exact dvd_lcmInterval (by omega) (by omega))
  have hh := neighbor_bound hm hk hd le_rfl he.dvd
  rw [mul_assoc (3 * _) (residual _ _ _) (residual _ _ _)] at hh
  let L := Nat.lcmUpto k
  let X := m + n + k + 1
  have hk' : k ^ 2 - 1 ≤ L ^ 2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hl 2)
  have hd' : d ^ 2 - 1 ≤ X * (m + n + 2 * k) := by
    rw [sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (by unfold X; omega) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (by unfold X; omega : 0 < 3 * X)
  apply hh.trans
  calc
    _ ≤ 3 * L ^ 2 * (X * (m + n + 2 * k)) * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hk') hd')
    _ = _ := by unfold L X; ring

/-- 两个邻项不能分别拥有超界的素因子。 -/
theorem exclude_neighbors {m n k d p q : ℕ} (hm : m = n + d) (hk : 2 ≤ k)
    (hd : k ≤ d) (hp : p.Prime) (hq : q.Prime) (h₁ : p ∣ d - 1) (h₂ : q ∣ d + 1)
    (hp' : (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) < p ^ 2)
    (hq' : (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) < q ^ 2) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hu := outside hk (by omega) he (by omega : n ≤ n + 1) (l := k - 1)
    (by omega) hp h₁ hp'
  have hv := outside hk (by omega) he (le_refl n) (l := k - 1) (by omega) hq h₂ hq'
  have hpos (D y l : ℕ) (hD : 0 < D) : 0 < residual D y l :=
    Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) hD
  have hh := (Nat.mul_le_mul (Nat.le_of_dvd (hpos _ _ _ (by omega)) hu)
    (Nat.le_of_dvd (hpos _ _ _ (by omega)) hv)).trans (small_product hm hk hd he)
  rw [sq] at hp' hq'
  rcases le_total p q with h | h
  · exact hp'.not_ge ((Nat.mul_le_mul_left _ h).trans hh)
  · exact hq'.not_ge ((Nat.mul_le_mul_right _ h).trans hh)

/-- 两个邻项都是素数时，直接给出间距的平方上界。 -/
theorem twin_gap {m n k d : ℕ} (hm : m = n + d) (hk : 2 ≤ k)
    (hd : k ≤ d) (hp : (d - 1).Prime) (hq : (d + 1).Prime)
    (he : lcmInterval m k = lcmInterval n k) :
    (d - 1) ^ 2 ≤ (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) := by
  by_contra! h
  exact exclude_neighbors hm hk hd hp hq dvd_rfl dvd_rfl h
    (h.trans_le (Nat.pow_le_pow_left (by omega) _)) he

/-- 两个邻项都是素数时，高度超过显式阈值的候选全部排除。 -/
theorem twin_height {m n k d : ℕ} (hm : m = n + d) (hk : 2 ≤ k)
    (hd : k ≤ d) (hp : (d - 1).Prime) (hq : (d + 1).Prime)
    (he : lcmInterval m k = lcmInterval n k) :
    m + n + k + 1 ≤ 32 * k ^ 2 * (Nat.lcmUpto k) ^ 5 := by
  let X := m + n + k + 1
  let L := Nat.lcmUpto k
  have h₁ : X ≤ 2 * L * k * d := height_gap hm (by omega) hd le_rfl he.dvd
  have h₂ : (d - 1) ^ 2 ≤ L ^ 3 * (2 * X) := (twin_gap hm hk hd hp hq he).trans
    (Nat.mul_le_mul_left _ (by unfold X; omega))
  have h₃ : d ≤ 2 * (d - 1) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by unfold X; omega : 0 < X)
  calc
    X * X = X ^ 2 := (sq _).symm
    _ ≤ (2 * L * k * (2 * (d - 1))) ^ 2 := Nat.pow_le_pow_left
      (h₁.trans (Nat.mul_le_mul_left _ h₃)) _
    _ = (4 * L * k) ^ 2 * (d - 1) ^ 2 := by ring
    _ ≤ (4 * L * k) ^ 2 * (L ^ 3 * (2 * X)) := Nat.mul_le_mul_left _ h₂
    _ = _ := by unfold L; ring

end Erdos677.Recurrence
