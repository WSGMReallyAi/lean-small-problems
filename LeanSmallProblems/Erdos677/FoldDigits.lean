module

public import LeanSmallProblems.Erdos677.FoldRange

/-!
# 首个活跃层和一次读完的高位

下方的活跃层继承上方的可实现性。奇数放大时，判定式等价于
两个商都位于中间一格。活跃性排除了恰好落在右端点的情形。
-/

@[expose] public section
namespace Erdos677.FoldDigits
open ShiftPulse ShiftTree ShiftPeak FoldClass FoldQuotient FoldCut
variable {k d s p n i j q r m x : ℕ}

lemma center (hq : 0 < q) (hr : r = 2 * m + 1) (hx : ¬q ∣ x) :
    (m * q ≤ x % (q * r) ∧ m * q + x % (q * r) ≤ q * r) ↔ x / q % r = m := by
  have h : x % (q * r) ≠ (m + 1) * q := by
    intro he
    have hh : x % (q * r) % q = 0 := Nat.mod_eq_zero_of_dvd
      (show q ∣ x % (q * r) by rw [he]; exact dvd_mul_left _ _)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q r)] at hh
    exact hx (Nat.dvd_of_mod_eq_zero hh)
  have ht : q * r = m * q + (m + 1) * q := by rw [hr]; ring
  rw [← Nat.mod_mul_right_div_self]
  have hl := Nat.le_div_iff_mul_le (x := m) (y := x % (q * r)) hq
  have hu := Nat.div_lt_iff_lt_mul (y := m + 1) (x := x % (q * r)) hq
  omega

theorem full (hq : 0 < q) (hr : r = 2 * m + 1) (ha : active k d q) :
    ShiftLift.full k d q r ↔ k / q % r = m ∧ d / q % r = m := by
  have hp : 0 < r := by omega
  have hu := (widths k d (Nat.mul_pos hq hp)).2.2.1
  have he : q * r = 2 * (m * q) + q := by rw [hr]; ring
  have hh := Nat.div_mul_le_self (width k d (q * r)) q
  have ht : width k d (q * r) / q ≤ m := by
    by_contra! hn
    have hv := (Nat.le_div_iff_mul_le hq).mp hn
    rw [Nat.succ_mul] at hv
    omega
  have hl : m ≤ width k d (q * r) / q ↔ m * q ≤ width k d (q * r) :=
    Nat.le_div_iff_mul_le hq
  rw [← center hq hr ha.1,← center hq hr ha.2]
  have ek := Nat.mod_lt k (Nat.mul_pos hq hp)
  have ed := Nat.mod_lt d (Nat.mul_pos hq hp)
  unfold ShiftLift.full
  have hw : 2 * (width k d (q * r) / q) + 1 = r ↔ m * q ≤ width k d (q * r) := by omega
  rw [hw]
  unfold width
  omega

theorem odd_digits (hp : Nat.Prime p) (ho : p ≠ 2) (hj : j ≤ Nat.log p k)
    (ha : active k d (p ^ j)) :
    ¬free k d s p j ↔
      k / p ^ j = (p ^ (Nat.log p k + 1 - j) - 1) / 2 ∧
      d / p ^ j % p ^ (Nat.log p k + 1 - j) = (p ^ (Nat.log p k + 1 - j) - 1) / 2 := by
  let r := p ^ (Nat.log p k + 1 - j)
  have he : r = 2 * ((r - 1) / 2) + 1 := by
    obtain ⟨t,ht⟩ : Odd r := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left ho)).pow
    omega
  have ht : k / p ^ j < r := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos j),mul_comm]
    unfold r
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.lt_pow_succ_log_self hp.one_lt k
  rw [free,ite_eq_right ho,not_not,full (pow_pos hp.pos _) he ha,Nat.mod_eq_of_lt ht]

theorem down (hk : 0 < k) (hs : folded k d s) (hp : Nat.Prime p)
    (hi : i ≤ j) (hj : j ≤ Nat.log p k) (ha : active k d (p ^ i))
    (hl : live k d s p j) : live k d s p i := by
  obtain ⟨a,hat⟩ := extreme k d j hp.pos (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
  have h₁ := hat j le_rfl hl.1
  obtain ⟨b,hb,he⟩ := (open_iff hk hs hp hj (n := a) (by omega)).mpr hl.2
  have h₂ := hat i hi ha
  exact ⟨ha,(open_iff hk hs hp (hi.trans hj) (n := a) (by omega)).mp
    ⟨b,hb.of_dvd (pow_dvd_pow p hi),he⟩⟩

theorem first_decides (hk : 0 < k) (hs : folded k d s) (hp : Nat.Prime p)
    (hi : 0 < i) (he : i ≤ Nat.log p k) (ha : active k d (p ^ i))
    (hf : ∀ j, 0 < j → j < i → ¬active k d (p ^ j)) :
    (∃ j, 0 < j ∧ j ≤ Nat.log p k ∧ live k d s p j) ↔ free k d s p i := by
  constructor
  · rintro ⟨j,hj,hj',hl⟩
    exact (down hk hs hp (le_of_not_gt fun h => hf j hj h hl.1) hj' ha hl).2
  exact fun h => ⟨i,hi,he,ha,h⟩

end Erdos677.FoldDigits
