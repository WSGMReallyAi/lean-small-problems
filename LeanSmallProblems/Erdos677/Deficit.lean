module

public import LeanSmallProblems.Erdos677.ScoreHeight

/-!
# Erdős 677 的逐格缺失因子与弱高度界

对任意系数和任意区域，逐格保留已经通过的素数幂。剩下的因子两两互素，
其乘积恰为使所有同余同时成立的最小正乘数。
-/

@[expose] public section
namespace Erdos677.Deficit
open Finset Packets Readout Signal Period Erdos677.Height
open scoped Nat

variable {m n k A B t q : ℕ} {S : Finset (ℕ × ℕ)}

def part (m n k A B : ℕ) (z : ℕ × ℕ) :=
  packet m n k z / (packet m n k z).gcd (eval A B (point m n k z)).natAbs

def cost (m n k A B : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∏ z ∈ S, part m n k A B z

def lossProduct (m n k : ℕ) := cost m n k (coef n m k) (coef m n k) (grid k)

theorem split (m n k A B : ℕ) (S : Finset (ℕ × ℕ)) :
    score m n k S A B * cost m n k A B S = Overlap.mass m n k S := by
  unfold score cost part Overlap.mass
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem part_dvd (m n k A B : ℕ) (z : ℕ × ℕ) :
    part m n k A B z ∣ packet m n k z :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem pos (hs : S ⊆ grid k) : 0 < cost m n k A B S := by
  exact prod_pos fun z hz ↦ Nat.pos_of_dvd_of_pos (part_dvd _ _ _ _ _ z)
    (packet_pos m n k (hs hz))

/-- 允许每格覆盖的次数不同，允许一个整数承担多个格子的因子。 -/
theorem powers (hs : S ⊆ grid k) (e : ℕ × ℕ → ℕ) :
    (∏ z ∈ S, part m n k A B z ^ e z) ∣ t ↔
      ∀ z ∈ S, part m n k A B z ^ e z ∣ t := by
  refine ⟨fun h z hz ↦ (dvd_prod_of_mem _ hz).trans h,prod_dvd_of_isRelPrime ?_⟩
  intro z hz w hw hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.Coprime.of_dvd
    (part_dvd _ _ _ _ _ _) (part_dvd _ _ _ _ _ _)
    (Packets.coprime m n le_rfl (hs hz) (hs hw) hne)).pow _ _)

theorem multiply_iff (hs : S ⊆ grid k) :
    cost m n k A B S ∣ t ↔ fits m n k S (t * A) (t * B) := by
  have h := powers (m := m) (n := n) (A := A) (B := B) (t := t) hs (fun _ ↦ 1)
  simp only [pow_one] at h
  rw [cost,h]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [Int.modEq_comm,Int.modEq_iff_dvd,Int.natCast_dvd,Nat.cast_mul,Nat.cast_mul,
    mul_assoc,mul_assoc,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast,mul_comm t]
  change part m n k A B z ∣ t ↔ packet m n k z ∣ (eval A B (point m n k z)).natAbs * t
  unfold part
  rcases Nat.eq_zero_or_pos (eval A B (point m n k z)).natAbs with he|hp
  · simp [he,Nat.div_self (packet_pos _ _ _ (hs hz))]
  exact outside_iff hp

theorem one_iff (hs : S ⊆ grid k) :
    cost m n k A B S = 1 ↔ fits m n k S A B := by
  simpa only [Nat.dvd_one,one_mul] using
    (multiply_iff (m := m) (n := n) (A := A) (B := B) (t := 1) hs)

/-- 首尾配对。在自然数中保留 2 的幂，避免奇数 k 的舍入损失。 -/
theorem paired (hk : 0 < k) :
    2 ^ (k - 1) * ((k - 1)! * Nat.lcmUpto k) ≤ (3 * k) ^ (k - 1) := by
  have h := central hk le_rfl
  rw [show k+k-1 = k+(k-1) by omega] at h
  apply (Nat.mul_le_mul_left (2 ^ (k-1)) (Nat.mul_le_mul_left (k-1)! h)).trans
  rw [← prodI_eq_factorial_mul_choose,← prod_Ioc_eq_prodI]
  let I := Ioc k (k+(k-1))
  have hi : #I = k-1 := by simp [I]
  let r := fun i : ℕ ↦ 3*k-i
  have hr (i) (h : i ∈ I) : r i ∈ I := by
    rw [mem_Ioc] at h ⊢
    unfold r
    omega
  have hv (i) (h : i ∈ I) : r (r i) = i := by
    rw [mem_Ioc] at h
    unfold r
    omega
  have he : (∏ i ∈ I, r i) = ∏ i ∈ I, i := prod_nbij' r r hr hr hv hv (fun _ _ ↦ rfl)
  have hu : (∏ i ∈ I, (2*i)*(2*r i)) ≤ ∏ _i ∈ I, (3*k)^2 := by
    apply Finset.prod_le_prod
    intro i hi'
    rw [mem_Ioc] at hi'
    have ha : 3*k = i + r i := by unfold r; omega
    rw [ha]
    nlinarith [sq_nonneg ((i:ℤ) - r i)]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,he,← sq] at hu
  simp only [prod_const,hi,← pow_mul] at hu
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [← pow_mul,mul_comm (k-1)]
  exact hu

theorem short_bound {W : ℕ} (hk : 0 < k) (hb : (m + 1) ^ k ≤ limit k W) :
    2 * (m + 1) ≤ max (3 * k) (2 * W) := by
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  calc
    _ ≤ 2^k * limit k W := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
    _ = 2^(k-1) * ((k-1)! * Nat.lcmUpto k) * (2*W) := by
      rw [show 2^k = 2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hk]]
      unfold limit
      ring
    _ ≤ max (3*k) (2*W) ^ (k-1) * max (3*k) (2*W) :=
      Nat.mul_le_mul ((paired hk).trans (Nat.pow_le_pow_left (le_max_left _ _) _))
        (le_max_right _ _)
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]

lemma scaled_lt (hk : 0 < k) :
    2 ^ k * ((k - 1)! * Nat.lcmUpto k) < (3 * k) ^ k := by
  calc
    _ = 2^(k-1) * ((k-1)! * Nat.lcmUpto k) * 2 := by
      rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel hk]
    _ < (3*k)^(k-1) * (3*k) := (Nat.mul_le_mul_right _ (paired hk)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]

/-- 弱高度界下，缺失乘积落在此范围内便只能等于一。 -/
theorem gap (hk : 0 < k) (hm : n + k ≤ m)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (ht : lossProduct m n k * (24 * k * (m + k)) ^ k < ((m + 1) ^ 2) ^ k) :
    lcmInterval m k = lcmInterval n k := by
  apply promote hk hm (S := grid k) Subset.rfl hb
  let L := Nat.lcmUpto k
  let C := max (coef n m k) (coef m n k)
  let Q := score m n k (grid k) (coef n m k) (coef m n k)
  have hs := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have hl : C ≤ 4 ^ k := by
    apply le_trans _ (lcmUpto_le_four_pow k)
    exact max_le (Nat.le_of_dvd (Nat.lcmUpto_pos _)
      (((dvd_mul_right _ _).trans hs).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))
      (coef_le hk hm)
  have he : Signal.total m n k = Q * lossProduct m n k := (split _ _ _ _ _ _).symm
  apply Nat.lt_of_mul_lt_mul_left (a := 2^k * ((k-1)! * L) * lossProduct m n k)
  calc
    _ ≤ (3*k)^k * lossProduct m n k * (4^k * 4^k * (m+k)^k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (scaled_lt hk).le)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (lcmUpto_le_four_pow k)))
    _ = 2 ^ k * (lossProduct m n k * (24 * k * (m + k)) ^ k) := by
      rw [mul_right_comm ((3*k)^k),← mul_pow,← mul_pow,← mul_pow,
        mul_left_comm (2^k),← mul_pow,mul_comm (lossProduct _ _ _)]
      ring
    _ < 2^k * ((m+1)^2)^k := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = 2^k * ((m+1)^k * (m+1)^k) := by rw [sq,mul_pow]
    _ ≤ 2^k * (limit k (Signal.total m n k) * (m+1)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = 2^k * ((k-1)! * L) * lossProduct m n k * (Q * (m+1)^k) := by
      rw [he]; unfold limit L; ring

theorem criterion {c : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hc : 0 < c)
    (ht : (24 * c + 1) * k ≤ m + 1) :
    lcmInterval m k = lcmInterval n k ↔
      (m + 1) ^ k ≤ limit k (Signal.total m n k) ∧ lossProduct m n k ≤ c ^ k := by
  constructor
  · intro he
    have hh := necessary hk hm he
    exact ⟨hh.2,((one_iff Subset.rfl).mpr hh.1.2).le.trans (Nat.one_le_pow _ _ hc)⟩
  rintro ⟨hb,hd⟩
  apply gap hk hm hb
  apply (Nat.mul_le_mul_right _ hd).trans_lt
  rw [← mul_pow]
  apply Nat.pow_lt_pow_left _ hk.ne'
  nlinarith [Nat.mul_le_mul_right (m+k) ht,Nat.mul_le_mul_left k ht]

/-- 只用弱高度界，不假定相等。 -/
theorem floor_mass {c : ℕ} (hk : 0 < k)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k)) (ht : 3 * k * c ≤ 2 * (m + 1)) :
    c ^ k < Signal.total m n k := by
  have hw : 0 < Signal.total m n k := prod_pos fun _ hz ↦ packet_pos _ _ _ hz
  apply Nat.lt_of_mul_lt_mul_left (a := (3*k)^k)
  calc
    _ ≤ (2*(m+1))^k := by rw [← mul_pow]; exact Nat.pow_le_pow_left ht _
    _ ≤ 2^k * limit k (Signal.total m n k) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
    _ = 2^k * ((k-1)! * Nat.lcmUpto k) * Signal.total m n k := by unfold limit; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (scaled_lt hk) hw

end Erdos677.Deficit
