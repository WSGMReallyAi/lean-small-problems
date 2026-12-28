module

public import LeanSmallProblems.Erdos677.Leading
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# 在真实行列中剥去小素数的全部幂

用互素性刻画小素数部分，使得剥离直接与乘积相容。
余下的格子两两互素并且对任意不超过长度的正整数都是单位。
-/

@[expose] public section
namespace Erdos677.RoughGrid
open Finset Packets
variable {k m n i j h l x a b u v : ℕ}

def Small (k a : ℕ) := ∀ t : ℕ, t.Coprime (Nat.lcmUpto k) → t.Coprime a

def Split (k x a u : ℕ) := x = a * u ∧ Small k a ∧ u.Coprime (Nat.lcmUpto k)

lemma split_exists (k x : ℕ) : ∃ a u, 0 < x → Split k x a u := by
  induction x using induction_on_primes with
  | zero => exact ⟨1, 1, by omega⟩
  | one => exact ⟨1, 1, fun _ => ⟨by simp, fun t _ => Nat.coprime_one_right t,
      Nat.coprime_one_left _⟩⟩
  | prime_mul p x hp ih =>
    obtain ⟨a, u, hu⟩ := ih
    by_cases hd : p ∣ Nat.lcmUpto k
    · refine ⟨p*a, u, fun hx => ?_⟩
      obtain ⟨e, s, c⟩ := hu (Nat.pos_of_mul_pos_left hx)
      exact ⟨by rw [e, mul_assoc], fun t ht =>
        (ht.of_dvd_right hd).mul_right (s t ht), c⟩
    refine ⟨a, p*u, fun hx => ?_⟩
    obtain ⟨e, s, c⟩ := hu (Nat.pos_of_mul_pos_left hx)
    exact ⟨by rw [e, mul_left_comm], s, (hp.coprime_iff_not_dvd.mpr hd).mul_left c⟩

noncomputable def low (k x : ℕ) := (split_exists k x).choose
noncomputable def rough (k x : ℕ) := (split_exists k x).choose_spec.choose

lemma spec (k : ℕ) (hx : 0 < x) : Split k x (low k x) (rough k x) :=
  (split_exists k x).choose_spec.choose_spec hx

lemma unique (h₁ : Split k x a u) (h₂ : Split k x b v) : u = v := by
  apply Nat.dvd_antisymm
  · apply (h₂.2.1 u h₁.2.2).dvd_of_dvd_mul_left
    rw [← h₂.1, h₁.1]
    exact dvd_mul_left _ _
  apply (h₁.2.1 v h₂.2.2).dvd_of_dvd_mul_left
  rw [← h₁.1, h₂.1]
  exact dvd_mul_left _ _

lemma pos (k : ℕ) (hx : 0 < x) : 0 < rough k x :=
  Nat.pos_of_mul_pos_left ((spec k hx).1 ▸ hx : 0 < low k x * rough k x)

lemma divide (k : ℕ) (hx : 0 < x) : rough k x ∣ x :=
  dvd_trans (dvd_mul_left _ (low k x)) (spec k hx).1.symm.dvd

lemma margin {f : ℕ → ℕ} (hx : 0 < x) (hf : ∀ j ∈ Ioc 0 k, 0 < f j)
    (he : x = x.gcd (Nat.lcmUpto k) * ∏ j ∈ Ioc 0 k, f j) :
    rough k x = ∏ j ∈ Ioc 0 k, rough k (f j) := by
  apply unique (spec k hx) (b := x.gcd (Nat.lcmUpto k) * ∏ j ∈ Ioc 0 k, low k (f j))
  refine ⟨?_, fun t ht => ?_, Nat.Coprime.prod_left fun j hj => (spec k (hf j hj)).2.2⟩
  · rw [mul_assoc, ← prod_mul_distrib]
    exact he.trans (congrArg (_ * ·) (prod_congr rfl fun j hj => (spec k (hf j hj)).1))
  exact (ht.of_dvd_right (Nat.gcd_dvd_right _ _)).mul_right
    (Nat.Coprime.prod_right fun j hj => (spec k (hf j hj)).2.1 t ht)

noncomputable def Z (m n k i j : ℕ) := rough k (packet m n k (i, j))

lemma packetPlus (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    0 < packet m n k (i, j) := packet_pos _ _ _ (mem_product.mpr ⟨hi,hj⟩ : (i, j) ∈ grid k)

lemma unit (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    (Z m n k i j).Coprime (Nat.lcmUpto k) := (spec k (packetPlus m n hi hj)).2.2

lemma pair (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hh : h ∈ Ioc 0 k) (hl : l ∈ Ioc 0 k) (hne : (i, j) ≠ (h, l)) :
    (Z m n k i j).Coprime (Z m n k h l) :=
  (Packets.coprime m n (le_refl k) (mem_product.mpr ⟨hi,hj⟩)
    (mem_product.mpr ⟨hh,hl⟩) hne).of_dvd (divide _ (packetPlus m n hi hj))
      (divide _ (packetPlus m n hh hl))

lemma row (he : lcmInterval m k = lcmInterval n k) (hi : i ∈ Ioc 0 k) :
    rough k (m+i) = ∏ j ∈ Ioc 0 k, Z m n k i j :=
  margin (f := fun j => packet m n k (i, j)) (by have := mem_Ioc.mp hi; omega)
    (fun j hj => packetPlus m n hi hj) (Height.edges he hi).1

lemma col (he : lcmInterval m k = lcmInterval n k) (hj : j ∈ Ioc 0 k) :
    rough k (n+j) = ∏ i ∈ Ioc 0 k, Z m n k i j :=
  margin (f := fun i => packet m n k (i, j)) (by have := mem_Ioc.mp hj; omega)
    (fun i hi => packetPlus m n hi hj) (Height.edges he hj).2

end Erdos677.RoughGrid
