module

public import LeanSmallProblems.Erdos677.IntervalMean

/-!
# 同时读取商与逐项超额之和

一次和消去平移量后，积的同余成为一个固定整数的整除。后者等于零时，
连续位置的整性与等号条件迫使每项偏差都为零。
-/

@[expose] public section
namespace Erdos677.CoverTrace
open Finset CoverFactors CoverLift

variable {x k y G Q t : ℕ}

def width (G y k : ℕ) := ∑ i ∈ Icc 1 k, slope G y i

def center (G y k i : ℕ) : ℤ :=
  (width G y k : ℤ) * (extra G y i + 1 : ℕ) - (mass G y k 0 : ℤ) * slope G y i

def obstruction (G y k : ℕ) : ℤ :=
  (width G y k : ℤ) ^ k - ∏ i ∈ Icc 1 k, center G y k i

lemma intercept (G y k : ℕ) : mass G y k 0 = ∑ i ∈ Icc 1 k, extra G y i := by
  simp [mass]

lemma linear (G y k t : ℕ) :
    mass G y k t = mass G y k 0 + width G y k * t := by
  rw [intercept, mass, width, sum_add_distrib, sum_mul]

lemma value (G y k t i : ℕ) : center G y k i =
    (width G y k : ℤ) * row G y t i - (mass G y k t : ℤ) * slope G y i := by
  rw [linear, row, center]
  push_cast
  ring

lemma centered (G y k : ℕ) :
    ∑ i ∈ Icc 1 k, center G y k i = (k : ℤ) * width G y k := by
  simp only [center, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_add_distrib, sum_const,
    smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, intercept, width]
  push_cast
  ring

lemma numerator {i : ℕ} (hi : i ∈ Icc 1 k) (G y : ℕ) :
    (part G y i : ℤ) * center G y k i =
      (width G y k : ℤ) * (y + i : ℕ) - (↑(mass G y k 0 * G) : ℤ) := by
  rw [center, mul_sub, mul_left_comm, ← Nat.cast_mul, start hi,
    mul_left_comm _ (mass G y k 0 : ℤ),
    ← Nat.cast_mul (part G y i), step, Nat.cast_mul (mass G y k 0)]

theorem eliminated (hk : 0 < k) (hd : lcmInterval x k ∣ lcmInterval y k)
    (hs : Q ∣ mass (lcmInterval x k) y k t) :
    (Q : ℤ) ∣ obstruction (lcmInterval x k) y k ↔
      (width (lcmInterval x k) y k) ^ k * ratio x k y t ≡
        (width (lcmInterval x k) y k) ^ k [MOD Q] := by
  let G := lcmInterval x k
  have hm : (mass G y k t : ℤ) ≡ 0 [ZMOD Q] :=
    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hs)
  have hh : ∏ i ∈ Icc 1 k, center G y k i ≡
      ∏ i ∈ Icc 1 k, ((width G y k : ℤ) * row G y t i) [ZMOD Q] := by
    apply Int.ModEq.prod
    intro i _
    rw [value G y k t i]
    simpa using (Int.ModEq.refl ((width G y k : ℤ) * row G y t i)).sub
      (hm.mul_right (slope G y i))
  rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Nat.cast_prod] at hh
  rw [obstruction, ← Int.modEq_iff_dvd, ← Int.natCast_modEq_iff, product hk hd,
    Nat.cast_mul, Nat.cast_pow]
  exact ⟨fun h => hh.symm.trans h, fun h => hh.trans h⟩

lemma coarse (hy : y < G) (hg : k ≤ G) :
    width G y k ≤ k * G ∧ mass G y k 0 ≤ k * (2 * G) := by
  constructor
  · have h := sum_le_sum (s := Icc 1 k) (f := slope G y) (g := fun _ => G)
      (fun _ _ => Nat.div_le_self _ _)
    simpa [width, Nat.card_Icc] using h
  rw [intercept]
  have hv : ∀ i ∈ Icc 1 k, extra G y i ≤ 2 * G := by
    intro i hi
    have := mem_Icc.mp hi
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self (y + i) _).trans (by omega))
  simpa [Nat.card_Icc] using sum_le_sum (g := fun _ => 2 * G) hv

theorem cap (hy : y < G) (hg : k ≤ G) :
    |obstruction G y k| ≤ ((2 * (2 * k * G ^ 2) ^ k : ℕ) : ℤ) := by
  obtain ⟨hd, hs⟩ := coarse hy hg
  let B := 2 * k * G ^ 2
  have hl : width G y k ≤ B :=
    hd.trans ((Nat.le_mul_of_pos_right _ (show 0 < 2 * G by omega)).trans_eq (by unfold B; ring))
  have hc (i : ℕ) (hi : i ∈ Icc 1 k) : |center G y k i| ≤ (B : ℤ) := by
    have ha : width G y k * (extra G y i + 1) ≤ B := by
      have h₁ := Nat.le_mul_of_pos_left (extra G y i + 1) (positive (by omega : 0 < G) y i)
      rw [start hi] at h₁
      have := mem_Icc.mp hi
      exact (Nat.mul_le_mul hd (show extra G y i + 1 ≤ 2 * G by omega)).trans_eq (by unfold B; ring)
    have hb : mass G y k 0 * slope G y i ≤ B :=
      (Nat.mul_le_mul hs (Nat.div_le_self G _)).trans_eq (by unfold B; ring)
    rw [center, ← Nat.cast_mul, ← Nat.cast_mul, abs_le]
    omega
  have hu : |∏ i ∈ Icc 1 k, center G y k i| ≤ (B : ℤ) ^ k := by
    rw [abs_prod]
    have h := prod_le_prod₀ (fun _ _ => abs_nonneg _) hc
    simpa [Nat.card_Icc] using h
  have hz : |(width G y k : ℤ) ^ k| ≤ (B : ℤ) ^ k := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left hl k
  exact (abs_sub _ _).trans ((add_le_add hz hu).trans_eq (by
    change _ = ((2 * B ^ k : ℕ) : ℤ)
    push_cast
    ring))

theorem zero_iff (hk : 0 < k) (hG : 0 < G) (hy : y < G) (hd : G ∣ lcmInterval y k) :
    obstruction G y k = 0 ↔ lcmInterval y k = G := by
  have hw : 0 < width G y k := sum_pos (fun j _ =>
    Nat.div_pos (Nat.le_of_dvd hG (Nat.gcd_dvd_left _ _)) (positive hG y j))
      ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  constructor
  · intro h
    have ht := IntervalMean.rigid hk hw (part G y) (center G y k)
      (fun i _ => positive hG y i) (fun _ hi => numerator hi G y)
      (centered _ _ _) (sub_eq_zero.mp h).symm
    apply CoverMoments.primitive hk hG hd hy
    intro i hi
    have hv := ht i hi
    rw [center, Nat.cast_add, Nat.cast_one, mul_add, mul_one, intercept] at hv
    change width G y k * extra G y i = _
    exact_mod_cast (show (width G y k : ℤ) * extra G y i =
      (↑(∑ j ∈ Icc 1 k, extra G y j) : ℤ) * slope G y i by omega)
  intro he
  have hs : mass G y k 0 = 0 := by
    rw [intercept]
    exact sum_eq_zero fun _ hi => CoverMoments.zero he hi
  have hc (i : ℕ) (hi : i ∈ Icc 1 k) : center G y k i = width G y k := by
    simp [center, CoverMoments.zero he hi, hs]
  rw [obstruction, prod_congr rfl hc, prod_const, Nat.card_Icc, Nat.add_sub_cancel, sub_self]

end Erdos677.CoverTrace
