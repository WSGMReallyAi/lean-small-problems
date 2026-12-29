module

public import LeanSmallProblems.Erdos677.GapWindow

/-!
# 从等差数列的平方整除恢复实际行因子

每行因子都是两侧对应项和间距平方的最大公因数。
因此同一个间距素数在两侧恰好命中同一行，且指数也相同。
-/

@[expose] public section
namespace Erdos677.GapCarrier
open Finset Period QuotientSquare GapWindow

variable {k u x d N H i j y a t r : ℕ} {q : ℕ → ℕ}

lemma factor (h : Profile k u N H x d q) (hi : i < k) : q i ∣ d := by
  rw [← h.split]
  exact dvd_prod_of_mem q (mem_range.mpr hi)

lemma residue (h : Profile k u N H x d q) (hx : (u + 1) * d < x + 1) (hi : i < k) :
    k * (x + 1 + i) ≡ (u + 1) * d [MOD q i ^ 2] := by
  have ht : (u + 1) * d ≤ k * (x + 1 + i) :=
    (show (u + 1) * d ≤ x + 1 + i by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact ((Nat.modEq_iff_dvd' ht).mpr (h.rows i hi).2).symm

lemma divides (h : Profile k u N H x d q) (hx : (u + 1) * d < x + 1) (hi : i < k) :
    q i ∣ x + 1 + i := by
  have hc := Nat.Coprime.of_dvd_left (factor h hi) (h.unit k (by omega) (by omega))
  apply hc.dvd_of_dvd_mul_left
  exact Nat.modEq_zero_iff_dvd.mp (((residue h hx hi).of_dvd
    (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (factor h hi) _)))

lemma other (h : Profile k u N H x d q) (hx : (u + 1) * d < x + 1) (hi : i < k)
    (hj : j < k) (hne : j ≠ i) : (q j).Coprime (x + 1 + i) := by
  have hc := Nat.Coprime.of_dvd_left (factor h hj) (h.unit (max i j - min i j)
    (by omega) (by omega))
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ (x + 1 + i)) hc).eq_one_of_dvd
  have h₁ := (Nat.gcd_dvd_left (q j) (x + 1 + i)).trans (divides h hx hj)
  have h₂ := Nat.gcd_dvd_right (q j) (x + 1 + i)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [show max i j - min i j = x + 1 + i - (x + 1 + j) by omega]
    exact Nat.dvd_sub h₂ h₁
  rw [show max i j - min i j = x + 1 + j - (x + 1 + i) by omega]
  exact Nat.dvd_sub h₁ h₂

theorem pairwise (h : Profile k u N H x d q) (hx : (u + 1) * d < x + 1) (hi : i < k)
    (hj : j < k) (hne : j ≠ i) : (q j).Coprime (q i) :=
  Nat.Coprime.of_dvd_right (divides h hx hi) (other h hx hi hj hne)

lemma exact_gcd (hd : d = t * r) (hy : t ∣ y) (hr : r.Coprime y)
    (ha : d.Coprime a) (hk : d.Coprime k) (he : k * y ≡ a * d [MOD t ^ 2]) :
    y.gcd (d ^ 2) = t := by
  have ht : t ∣ d := hd ▸ dvd_mul_right _ _
  have h₁ := (Nat.Coprime.of_dvd_left ht hk).symm.pow_right 2
  have h₂ := (Nat.Coprime.of_dvd_left ht ha).symm.pow_right 2
  have h₃ := (Nat.Coprime.of_dvd_right hy hr).gcd_eq_one
  have hh := he.gcd_eq
  rw [h₁.gcd_mul_left_cancel, h₂.gcd_mul_left_cancel, hd, sq, Nat.gcd_mul_left, h₃, mul_one] at hh
  rw [hd, mul_pow, Nat.gcd_comm, mul_comm (t ^ 2), (hr.pow_left 2).gcd_mul_left_cancel,
    Nat.gcd_comm, sq, hh]

theorem exact_rows (h : Profile k u N H x d q) (hu : u + 1 ≤ k)
    (hx : (u + 1) * d < x + 1) (hi : i < k) :
    (x + 1 + i).gcd (d ^ 2) = q i ∧ (x + d + 1 + i).gcd (d ^ 2) = q i := by
  let r := ∏ j ∈ (range k).erase i, q j
  have hd : d = q i * r := h.split.symm.trans (mul_prod_erase _ q (mem_range.mpr hi)).symm
  have hr : r.Coprime (x + 1 + i) := Nat.Coprime.prod_left fun j hj =>
    other h hx hi (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have hv : r ∣ d := hd ▸ dvd_mul_left _ _
  have hm : x + 1 + i + d ≡ x + 1 + i [MOD r] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hv).add_left (x + 1 + i)
  have hr' : r.Coprime (x + 1 + i + d) := Nat.Coprime.symm
    (Nat.coprime_iff_gcd_eq_one.mpr (hm.gcd_eq.trans hr.symm.gcd_eq_one))
  have hk := h.unit k (by omega) (by omega)
  have hz := residue h hx hi
  refine ⟨exact_gcd hd (divides h hx hi) hr (h.unit (u + 1) (by omega) (by omega)) hk hz, ?_⟩
  rw [show x + d + 1 + i = x + 1 + i + d by omega]
  apply exact_gcd hd (dvd_add (divides h hx hi) (factor h hi)) hr'
    (h.unit (u + 1 + k) (by omega) (by omega)) hk
  rw [mul_add, add_mul (u + 1)]
  exact hz.add_right _

lemma primitive {A B : ℕ} (he : (a + k) * A = a * B) (hy : a * d < k * y)
    (hk : 0 < k) (hu : y < (a + k) * d) (ha : 0 < A) :
    a * gap A B d y = A * raw a k d y ∧ 0 < gap A B d y ∧ gap A B d y < k * B * d := by
  have hp : 0 < raw a k d y := Nat.sub_pos_of_lt hy
  have h₁ : a * gap A B d y = A * raw a k d y := by
    unfold gap raw
    rw [Nat.mul_sub, Nat.mul_sub, ← mul_assoc a B, ← he]
    have h₂ : (a + k) * A * y = A * (k * y) + a * A * y := by ring
    rw [h₂, show a * (A * (y + d)) = A * (a * d) + a * A * y by ring, Nat.add_sub_add_right]
  have h₂ := Nat.mul_pos ha hp
  rw [← h₁] at h₂
  refine ⟨h₁, Nat.pos_of_mul_pos_left h₂, ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  rw [h₁, show a * (k * B * d) = k * (a * B) * d by ring, ← he]
  have hl : raw a k d y < k * ((a + k) * d) :=
    (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_left hu hk)
  exact (Nat.mul_lt_mul_of_pos_left hl ha).trans_eq (by ring)

theorem squares (h : Profile k u N H x d q) (hu : u + 1 ≤ k)
    (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) (hi : i < k) :
    let A := coef x (x + d) k
    let B := coef (x + d) x k
    let E := gap A B d (x + 1 + i)
    0 < E ∧ E < k * B * d ∧ q i ^ 2 ∣ E := by
  have hr : (u + 1 + k) * coef x (x + d) k = (u + 1) * coef (x + d) x k := by
    simpa only [coef, h.first, h.second] using SymbolOverlap.ends he
  have hz : (u + 1) * d < k * (x + 1 + i) := (show (u + 1) * d < x + 1 + i by omega).trans_le
    (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨ha, hp, hl⟩ := primitive hr hz (by omega) (by omega) (coef_pos _ _ _)
  refine ⟨hp, hl, ?_⟩
  apply ((Nat.Coprime.of_dvd_left (factor h hi)
    (h.unit (u + 1) (by omega) (by omega))).pow_left 2).dvd_of_dvd_mul_left
  rw [ha]
  exact dvd_mul_of_dvd_right (h.rows i hi).2 _

theorem common (h : Profile k u N H x d q) (hx : (u + 1) * d < x + 1)
    {v : ℕ} (hv : d ∣ v) : d ∣ lcmInterval (x + v) k := by
  apply Int.natCast_dvd_natCast.mp
  rw [← h.split, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hn
    exact (pairwise h hx (mem_range.mp hj) (mem_range.mp hi) hn).isCoprime
  intro i hi
  have hi' := mem_range.mp hi
  apply Int.natCast_dvd_natCast.mpr
  exact (dvd_add (divides h hx hi') ((factor h hi').trans hv)).trans
    (dvd_lcmInterval (by omega) (by omega))

theorem every (h : Profile k u N H x d q) (hu : u + 1 ≤ k)
    (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) (hi : i < k)
    (ht : t ∣ d) (hc : t.gcd (lcmInterval x k) ∣ x + 1 + i) :
    t ^ 2 ∣ gap (coef x (x + d) k) (coef (x + d) x k) d (x + 1 + i) := by
  have hm : d ∣ lcmInterval x k := by simpa using common h hx (dvd_zero d)
  rw [Nat.gcd_eq_left (ht.trans hm)] at hc
  have hh := Nat.dvd_gcd hc (ht.trans (dvd_pow_self d (by decide : 2 ≠ 0)))
  rw [(exact_rows h hu hx hi).1] at hh
  exact (pow_dvd_pow_of_dvd hh 2).trans (squares h hu he hx hy hi).2.2

end Erdos677.GapCarrier
