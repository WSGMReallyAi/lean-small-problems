module

public import LeanSmallProblems.Erdos677.GapPrecision

/-!
# 间距平方的精度在全覆盖处何时足够

若间距平方和早段的最大公因数恰是间距，平方同余传到覆盖商模间距。
起点足够高、损耗不降时，覆盖商的范围小于该模数。
-/

@[expose] public section
namespace Erdos677.GapCover
open Finset Period GapWindow GapCarrier GapPrecision

variable {k u x d N H Y X : ℕ} {q : ℕ → ℕ}

theorem gcd_early (h : Profile k u N H x d q) (hu : u + 1 ≤ k) (hx : (u + 1) * d < x + 1) :
    (d ^ 2).gcd (lcmInterval x k) = d := by
  have hh : ∀ i ∈ Ioc x (x + k), 0 < id i :=
    fun i hi => Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have hm : d ∣ lcmInterval x k := by simpa using common h hx (dvd_zero d)
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (dvd_pow_self _ (by decide)) hm)
  rw [lcmInterval, ← WindowValuation.carrier_eq _ hh]
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
  let j := i - (x + 1)
  have hj : j < k := by unfold j; omega
  change (d ^ 2).gcd i ∣ d
  rw [Nat.gcd_comm, show i = x + 1 + j by unfold j; omega, (exact_rows h hu hx hj).1]
  exact factor h hj

theorem quotient (hd : 1 < d) (hg : (d ^ 2).gcd X = d)
    (hm : Y ≡ X [MOD d ^ 2]) (h : X ∣ Y) (hl : Y < d * X) : Y = X := by
  obtain ⟨n, rfl⟩ := h
  have he : X * n ≡ X * 1 [MOD d ^ 2] := by simpa using hm
  have hu := Nat.ModEq.cancel_left_div_gcd (by positivity) he
  rw [hg, sq, Nat.mul_div_cancel_left _ (by omega)] at hu
  rw [mul_comm d] at hl
  rw [hu.eq_of_lt_of_lt (Nat.lt_of_mul_lt_mul_left hl) hd, mul_one]

lemma power (hk : 4 ≤ k) :
    (k - 2 + 1) ^ k < k ^ 2 * (k - 2) ^ k := by
  have hh := GapSeed.fall_power (show 3 ≤ k - 1 by omega) (show 0 < 1 by omega)
  rw [show 1 + (k - 1) = k by omega, one_mul] at hh
  have he : k - 2 + 1 ≤ k * (k - 2) := by
    have := Nat.le_mul_of_pos_right k (show 0 < k - 2 by omega)
    omega
  have ht := Nat.mul_lt_mul_of_lt_of_le hh he (by omega : 0 < k * (k - 2))
  rw [← pow_succ, mul_mul_mul_comm k _ k,
    ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), ← sq] at ht
  exact ht

theorem upper (hk : 4 ≤ k) (hd : k ^ 2 ≤ d) (hx : (k - 2) * d < x + 1)
    (hf : loss x k ≤ loss (x + d) k) : lcmInterval (x + d) k < d * lcmInterval x k := by
  have hh := ReturnRate.falling_product (by omega : 0 < k) (p := k - 2) (q := 1)
    (by simpa using hx : (k - 2) * d < 1 * (x + 1))
  have hb := (power hk).le.trans (Nat.mul_le_mul_right _ hd)
  have ht := hh.trans_le (Nat.mul_le_mul_right _ hb)
  rw [mul_comm d, mul_assoc] at ht
  have hl := Nat.lt_of_mul_lt_mul_left ht
  rw [← recover, ← recover] at hl
  apply Nat.lt_of_mul_lt_mul_left (a := loss x k)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_right _ hf).trans_lt hl

theorem close (hk : 4 ≤ k) (hd : k ^ 2 ≤ d) (hx : (k - 2) * d < x + 1)
    (hf : loss x k ≤ loss (x + d) k) (hg : (d ^ 2).gcd (lcmInterval x k) = d)
    (hm : lcmInterval (x + d) k ≡ lcmInterval x k [MOD d ^ 2])
    (hc : lcmInterval x k ∣ lcmInterval (x + d) k) :
    lcmInterval (x + d) k = lcmInterval x k :=
  quotient (by nlinarith) hg hm hc (upper hk hd hx hf)

lemma losses (h : Profile k u N H x d q) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hk : 4 ≤ k) : loss x k < loss (x + d) k := by
  apply Nat.lt_of_mul_lt_mul_left (a := u + 1)
  rw [GapSeed.ratio he h.first h.second]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (loss_pos x k)

theorem missing (h : Profile k u N H x d q) (hk : 4 ≤ k) (ha : k ≤ u + 1 + 2)
    (hu : u + 1 ≤ k) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) :
    ¬ lcmInterval x k ∣ lcmInterval (x + d) k := by
  have ht := h.large
  have hm := (joint h hu he hx hy).2
  have hg := gcd_early h hu hx
  have hl := (Nat.mul_le_mul_right d (show k - 2 ≤ u + 1 by omega)).trans_lt hx
  intro hc
  have eq := close hk (by omega) hl (losses h he hk).le hg hm hc
  exact h.fail (by rw [eq])

theorem reverse_missing (h : Profile k u N H x d q) (hk : 4 ≤ k)
    (hu : u + 1 ≤ k) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) :
    ¬ lcmInterval (x + d) k ∣ lcmInterval x k := by
  have ht := h.large
  have hm := (joint h hu he hx hy).2
  have hg := gcd_early h hu hx
  have hd : u + 1 + k ≤ d := by nlinarith
  have hp : prodI x k < prodI (x + d) k :=
    (prodI_le_pow _ _).trans_lt ((Nat.pow_lt_pow_left (by omega : x + k < x + d + 1)
      (by omega : k ≠ 0)).trans_le (pow_le_prodI _ _))
  rw [← recover, ← recover] at hp
  have hb := Nat.mul_lt_mul_of_pos_left hp (show 0 < u + 1 by omega)
  rw [← mul_assoc (u + 1) (loss (x + d) k), GapSeed.ratio he h.first h.second] at hb
  have hl : lcmInterval x k < d * lcmInterval (x + d) k := by
    apply Nat.lt_of_mul_lt_mul_left (a := loss x k)
    apply lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < u + 1))
    apply hb.trans_le
    rw [mul_left_comm (loss x k) d, mul_assoc]
    exact Nat.mul_le_mul_right _ hd
  intro hc
  have hg' : (d ^ 2).gcd (lcmInterval (x + d) k) = d := by
    rw [Nat.gcd_comm, hm.gcd_eq, Nat.gcd_comm, hg]
  have eq := quotient (by omega) hg' hm.symm hc hl
  exact h.fail (by rw [eq])

end Erdos677.GapCover
