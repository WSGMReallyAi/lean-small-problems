module

public import LeanSmallProblems.Erdos677.SymbolLift

/-!
# 同时固定真实区间的整张交叉公因数表

沿任意非共振整数方向选取公用步长。每个交点的公因数在整条射线上不变。
-/

@[expose] public section
namespace Erdos677.SymbolRay
open Finset Packets
variable {x y s t T k m n M : ℕ}

def det (s t x y : ℕ) := ((t : ℤ)*x - s*y).natAbs

lemma anchor (s t x y : ℕ) : x.gcd y ∣ det s t x y := by
  apply Int.natCast_dvd.mp
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)

lemma preserve (hd : det s t x y ∣ T) :
    (x + s * T).gcd (y + t * T) = x.gcd y := by
  have h : det s t (x + s * T) (y + t * T) = det s t x y := by
    unfold det
    push_cast
    congr 1
    ring
  have h₁ := (anchor s t x y).trans hd
  have h₂ := (anchor s t (x + s * T) (y + t * T)).trans (h.dvd.trans hd)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h₂ s)).mpr
      (Nat.gcd_dvd_left _ _)) ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h₂ t)).mpr
      (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right h₁ s))
    (dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right h₁ t))

def weight (m n s t : ℕ) (z : ℕ × ℕ) := det s t (m + z.1) (n + z.2)

def Free (m n k s t : ℕ) := ∀ z ∈ grid k, 0 < weight m n s t z

def period (m n k s t M : ℕ) :=
  M * (prodI m k * prodI n k) * ∏ z ∈ grid k, weight m n s t z

lemma straight (hm : n + k ≤ m) : Free m n k 1 1 := by
  rintro ⟨i, j⟩ hz
  simp only [grid, mem_product, mem_Ioc] at hz
  simp only [weight, det, Nat.cast_one, one_mul]
  omega

lemma positive (hf : Free m n k s t) (hM : 0 < M) : 0 < period m n k s t M := by
  have h (a : ℕ) : 0 < prodI a k := by
    rw [← Literature.consecutive]
    exact prod_pos fun i hi => by have := mem_Ioc.mp hi; omega
  exact Nat.mul_pos (Nat.mul_pos hM (Nat.mul_pos (h m) (h n))) (prod_pos hf)

lemma step (hd : period m n k s t M ∣ T) : M * (prodI m k * prodI n k) ∣ T :=
  (dvd_mul_right _ _).trans hd

lemma same_cell (hd : period m n k s t M ∣ T) {z : ℕ × ℕ} (hz : z ∈ grid k) :
    cell (m + s * T) (n + t * T) z = cell m n z := by
  have hw : weight m n s t z ∣ T :=
    (dvd_prod_of_mem _ hz).trans ((dvd_mul_left _ _).trans hd)
  unfold cell
  rw [add_right_comm m, add_right_comm n]
  exact preserve hw

theorem same_packet (hd : period m n k s t M ∣ T) {z : ℕ × ℕ} (hz : z ∈ grid k) (H : ℕ) :
    packet (m + s * T) (n + t * T) H z = packet m n H z := by
  rw [packet, same_cell hd hz, packet]

lemma fixed_rows (hd : period m n k s t M ∣ T) {i : ℕ} (hi : i ∈ Ioc 0 k) :
    Height.rows (m + s * T) (n + t * T) k i = Height.rows m n k i :=
  prod_congr rfl fun _ hj => same_packet hd (mem_product.mpr ⟨hi,hj⟩) k

theorem misses (hk : 0 < k) (hs : 0 < s) (hd : period m n k s t M ∣ T)
    (hb : Nat.lcmUpto k * Height.rows m n k 1 ≤ T) :
    lcmInterval (m + s * T) k ≠ lcmInterval (n + t * T) k := by
  intro he
  have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide, hk⟩
  have h := (Height.edges he hi).1
  rw [fixed_rows hd hi] at h
  have hu := Nat.mul_le_mul_right (Height.rows m n k 1)
    (Nat.gcd_le_right (m + s * T+1) (Nat.lcmUpto_pos k))
  have ht : T ≤ s * T := Nat.le_mul_of_pos_left T hs
  omega

end Erdos677.SymbolRay
