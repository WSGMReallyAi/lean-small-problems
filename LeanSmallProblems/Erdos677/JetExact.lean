module

public import LeanSmallProblems.Erdos677.BinomialShift

/-!
# 二项式平移的精确公共模数

用 Pascal 递推和最小公倍数消去所有次数，不需要逐素数讨论。
非空次数区间是必要的。
-/

@[expose] public section
namespace Erdos677.JetExact
open Finset

/-- Pascal 递推使相邻一行的低次二项式系数成为模 d 的单位。 -/
theorem previous_coprime {n d k : ℕ}
    (h : ∀ i, 0 < i → i ≤ k → d ∣ (n + 1).choose i) :
    ∀ i ≤ k, d.Coprime (n.choose i) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := h (i+1) (Nat.succ_pos _) hi
    rw [Nat.choose_succ_succ] at hh
    have g := Nat.gcd_dvd_left d (n.choose (i + 1))
    have ht := (Nat.dvd_add_iff_left (Nat.gcd_dvd_right d (n.choose (i + 1)))).mpr (g.trans hh)
    apply Nat.coprime_iff_gcd_eq_one.mpr
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd g ht).trans (ih (by omega)).gcd_eq_one.dvd)

/-- 每个 t 的因子与 d 一起出现在 n 和 L 的任何公倍数中。 -/
theorem joint_multiple {n d k M : ℕ} (hk : 0 < k)
    (h : ∀ i, 0 < i → i ≤ k → d ∣ n.choose i)
    (hn : n ∣ M) (hl : Nat.lcmUpto k ∣ M) : d * Nat.lcmUpto k ∣ M := by
  have hd : d ∣ n := by simpa using h 1 (by decide) hk
  rw [← Nat.dvd_div_iff_mul_dvd (hd.trans hn)]
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  have htm : t ∣ M := (Finset.dvd_lcm (f := id) ht).trans hl
  change t ∣ M / d
  rw [Nat.dvd_div_iff_mul_dvd (hd.trans hn),mul_comm d,
    ← Nat.dvd_div_iff_mul_dvd htm]
  cases n with
  | zero =>
    have hm : M = 0 := by simpa using hn
    simp [hm]
  | succ n =>
    cases t with
    | zero => omega
    | succ i =>
      apply (previous_coprime h i (by omega)).dvd_of_dvd_mul_right
      apply (Nat.mul_dvd_mul_iff_left (Nat.succ_pos i)).mp
      rw [← mul_assoc,Nat.mul_div_cancel' htm,mul_comm _ d]
      apply dvd_trans _ (Nat.mul_dvd_mul_right hn (n.choose i))
      rw [Nat.add_one_mul_choose_eq]
      exact Nat.mul_dvd_mul_right (h _ (Nat.succ_pos _) ht₂) _

theorem choose_iff {n d k : ℕ} (hk : 0 < k) :
    (∀ i, 0 < i → i ≤ k → d ∣ n.choose i) ↔ d ∣ n / n.gcd (Nat.lcmUpto k) := by
  constructor
  · intro h
    have ht := joint_multiple hk h (Nat.dvd_lcm_left n (Nat.lcmUpto k))
      (Nat.dvd_lcm_right _ _)
    have hu := Nat.mul_dvd_mul_left (n.gcd (Nat.lcmUpto k)) ht
    rw [Nat.gcd_mul_lcm,← mul_assoc] at hu
    rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]
    exact (Nat.mul_dvd_mul_iff_right (Nat.lcmUpto_pos _)).mp hu
  · intro h i hi hik
    cases i with
    | zero => omega
    | succ i => exact h.trans (Packets.outside_choose (dvd_refl n) hik)

theorem shift_to_choose {n x d k : ℕ}
    (h : ∀ i, 0 < i → i ≤ k → ((n + x).choose i : ℤ) ≡ x.choose i [ZMOD d]) :
    ∀ i, 0 < i → i ≤ k → d ∣ n.choose i := by
  intro i hi hik
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => omega
    | succ i =>
      have he := (h (i + 1) (Nat.succ_pos _) hik).symm
      rw [Int.modEq_iff_dvd] at he
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ',sum_range_succ] at he
      simp only [Nat.choose_zero_right,tsub_zero,one_mul,tsub_self,mul_one,
        Nat.cast_add, add_sub_cancel_right] at he
      have hh : d ∣ ∑ j ∈ range i, n.choose (j+1) * x.choose (i+1-(j+1)) := by
        apply dvd_sum
        intro j hj
        have := mem_range.mp hj
        exact dvd_mul_of_dvd_left (ih _ (by omega) (Nat.succ_pos _) (by omega)) _
      apply (Nat.dvd_add_iff_right hh).mpr
      exact_mod_cast he


/-- 任意固定基点 x 足够恢复同一个最大模数。 -/
theorem shift_iff {n x d k : ℕ} (hk : 0 < k) :
    (∀ i, 0 < i → i ≤ k → ((n + x).choose i : ℤ) ≡ x.choose i [ZMOD d]) ↔
      d ∣ n / n.gcd (Nat.lcmUpto k) := by
  refine ⟨fun h ↦ (choose_iff hk).mp (shift_to_choose h),?_⟩
  intro hd i _ hik
  have hh := Packets.choose_shift x (dvd_refl n) hik
  rw [Int.modEq_iff_dvd] at hh ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) hh

theorem both_iff {n m x y d k : ℕ} (hk : 0 < k) :
    ((∀ i, 0 < i → i ≤ k → ((n + x).choose i : ℤ) ≡ x.choose i [ZMOD d]) ∧
      (∀ i, 0 < i → i ≤ k → ((m + y).choose i : ℤ) ≡ y.choose i [ZMOD d])) ↔
      d ∣ n.gcd m / (n.gcd m).gcd (Nat.lcmUpto k) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hn := (shift_iff hk).mp h₁
    have hm := (shift_iff hk).mp h₂
    rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)] at hn hm ⊢
    exact Nat.dvd_gcd
      ((Nat.mul_dvd_mul_right
        (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left n m)) d).trans hn)
      ((Nat.mul_dvd_mul_right
        (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_right n m)) d).trans hm)
  · intro hd
    have ho {a b : ℕ} (h : n.gcd m ∣ a) :
        ∀ i, 0 < i → i ≤ k → ((a + b).choose i : ℤ) ≡ b.choose i [ZMOD d] := by
      intro i _ hik
      have he := Packets.choose_shift b h hik
      rw [Int.modEq_iff_dvd] at he ⊢
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) he
    exact ⟨ho (Nat.gcd_dvd_left _ _),ho (Nat.gcd_dvd_right _ _)⟩

theorem packet_iff {m n k d : ℕ} {z : ℕ × ℕ} (hz : z ∈ Packets.grid k) :
    ((∀ i, 0 < i → i ≤ k → ((k + m).choose i : ℤ) ≡ (k - z.1).choose i [ZMOD d]) ∧
      (∀ i, 0 < i → i ≤ k → ((k + n).choose i : ℤ) ≡ (k - z.2).choose i [ZMOD d])) ↔
      d ∣ Packets.packet m n k z := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp (mem_product.mp hz).1
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).2
  rw [show k + m = m + z.1 + (k - z.1) by omega,
      show k + n = n + z.2 + (k - z.2) by omega]
  exact both_iff (hx₁.trans_le hx₂)

/-- 任意次数盒中所有整数线性组合的精确公共模数。次数 D 可超过网格边长。 -/
theorem binValue_iff {m n k d D : ℕ} (hD : 0 < D)
    {z : ℕ × ℕ} (hz : z ∈ Packets.grid k) :
    (∀ c : Packets.Box D → ℤ, Packets.binValue c (k + m) (k + n) ≡
      Packets.binValue c (k - z.1) (k - z.2) [ZMOD d]) ↔ d ∣ Packets.packet m n D z := by
  have hx := (mem_Ioc.mp (mem_product.mp hz).1).2
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).2
  constructor
  · intro h
    have hh := both_iff (n := m + z.1) (m := n + z.2) (x := k - z.1) (y := k - z.2)
      (d := d) hD
    rw [show m + z.1 + (k - z.1) = k + m by omega,
        show n + z.2 + (k - z.2) = k + n by omega] at hh
    apply hh.mp
    constructor
    · intro i _ hi
      have he := h (fun u ↦ if u = (⟨i,by omega⟩,0) then 1 else 0)
      simpa [Packets.binValue,ite_mul] using he
    · intro i _ hi
      have he := h (fun u ↦ if u = (0,⟨i,by omega⟩) then 1 else 0)
      simpa [Packets.binValue,ite_mul] using he
  · intro hd c
    have he := Packets.binValue_mod (m := m) (n := n) c (le_refl D) hz
    rw [Int.modEq_iff_dvd] at he ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) he

end Erdos677.JetExact
