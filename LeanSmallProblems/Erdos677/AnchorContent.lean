module

public import LeanSmallProblems.Erdos677.Packets

/-!
# 从变方向的消元等式提取全部格子的公因数

变量 X 是投影的方向。左边为两个整数值的多项式线性组合。
等式本身是输入，右边允许有任意剩余因子，包括零。
-/

@[expose] public section
namespace Erdos677.AnchorContent
open Polynomial Finset Packets

noncomputable def size : ℤ[X] →* ℕ where
  toFun f := f.content.natAbs
  map_one' := by simp [content_one]
  map_mul' := by intro f g; rw [content_mul, Int.natAbs_mul]

theorem size_dvd (f : ℤ[X]) (j : ℕ) : size f ∣ (f.coeff j).natAbs :=
  Int.natAbs_dvd_natAbs.mpr (content_dvd_coeff j)

theorem dvd_size {f : ℤ[X]} {a : ℕ} : a ∣ size f ↔ C (a : ℤ) ∣ f := by
  rw [← dvd_content_iff_C_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rfl

noncomputable def line (u v : ℕ) : ℤ[X] := C (u : ℤ) + C (v : ℤ) * X

theorem size_line (u v : ℕ) : size (line u v) = u.gcd v := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · simpa [line] using size_dvd (line u v) 0
    · simpa [line] using size_dvd (line u v) 1
  · rw [dvd_size]
    exact dvd_add (map_dvd C (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      (dvd_mul_of_dvd_left (map_dvd C (Int.natCast_dvd_natCast.mpr
        (Nat.gcd_dvd_right _ _))) _)

variable {p q : ℤ} {A B D : ℤ[X]} {m n k H : ℕ} {S : Finset (ℕ × ℕ)}
  {r : ℕ × ℕ → ℕ}

theorem combo (p q : ℤ) (A B : ℤ[X]) :
    p.natAbs.gcd q.natAbs ∣ size (C p * A + C q * B) := by
  rw [dvd_size]
  exact dvd_add (dvd_mul_of_dvd_left (map_dvd C (Int.dvd_natAbs.mp
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))) _)
    (dvd_mul_of_dvd_left (map_dvd C (Int.dvd_natAbs.mp
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))) _)

theorem upper (he : C p * A + C q * B =
    D * ∏ z ∈ S, line (m + z.1) (n + z.2) ^ r z) :
    p.natAbs.gcd q.natAbs ∣ size D * ∏ z ∈ S, cell m n z ^ r z := by
  have h := combo p q A B
  simp only [he, map_mul, map_prod, map_pow, size_line] at h
  exact h

theorem lower (hk : k ≤ H) (hs : S ⊆ grid k)
    (hp : ∀ z ∈ S, packet m n H z ^ r z ∣ p.natAbs)
    (hq : ∀ z ∈ S, packet m n H z ^ r z ∣ q.natAbs) :
    (∏ z ∈ S, packet m n H z ^ r z) ∣ p.natAbs.gcd q.natAbs :=
  prod_dvd_of_isRelPrime (fun _ hz _ hw hne ↦ Nat.coprime_iff_isRelPrime.mp
    ((coprime m n hk (hs hz) (hs hw) hne).pow _ _))
    (fun z hz ↦ Nat.dvd_gcd (hp z hz) (hq z hz))

theorem cost (m n H : ℕ) (S : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℕ) :
    (∏ z ∈ S, cell m n z ^ r z) ∣
      Nat.lcmUpto H ^ (∑ z ∈ S, r z) * ∏ z ∈ S, packet m n H z ^ r z := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_dvd_prod_of_dvd
  intro z _
  rw [← mul_pow]
  exact pow_dvd_pow_of_dvd (cell_dvd m n H z) _

theorem sandwich (hk : k ≤ H) (hs : S ⊆ grid k)
    (hp : ∀ z ∈ S, packet m n H z ^ r z ∣ p.natAbs)
    (hq : ∀ z ∈ S, packet m n H z ^ r z ∣ q.natAbs)
    (he : C p * A + C q * B = D * ∏ z ∈ S, line (m + z.1) (n + z.2) ^ r z)
    (j : ℕ) :
    ∃ a : ℕ, p.natAbs.gcd q.natAbs = (∏ z ∈ S, packet m n H z ^ r z) * a ∧
      a ∣ (D.coeff j).natAbs * Nat.lcmUpto H ^ (∑ z ∈ S, r z) := by
  obtain ⟨a,ha⟩ := lower hk hs hp hq
  refine ⟨a,ha,?_⟩
  have hw : 0 < ∏ z ∈ S, packet m n H z ^ r z :=
    prod_pos (fun z hz ↦ pow_pos (packet_pos m n H (hs hz)) _)
  have hb := (upper he).trans (Nat.mul_dvd_mul (size_dvd D j) (cost m n H S r))
  rw [ha, ← mul_assoc, mul_comm _ (∏ z ∈ S, packet m n H z ^ r z)] at hb
  exact Nat.dvd_of_mul_dvd_mul_left hw hb

end Erdos677.AnchorContent
