module

public import LeanSmallProblems.Erdos677.SymbolWitness

/-!
# 只放大与指定方向平行的格子

所有交点公因数都不减小，平行者至少有指定一格能任意增长。
不需要任何两个方向不同的假设。
-/

@[expose] public section
namespace Erdos677.SymbolInflate
open Finset Packets RoughGrid SymbolMargins SymbolRay SymbolTrace
variable {k m n i j M T s t x y : ℕ}

def stride (m n k s t M : ℕ) :=
  M * (prodI m k * prodI n k) * ∏ z ∈ grid k, max 1 (weight m n s t z)

lemma base (hd : stride m n k s t M ∣ T) : M * (prodI m k * prodI n k) ∣ T :=
  (dvd_mul_right _ _).trans hd

lemma positive (m n k s t : ℕ) (hM : 0 < M) : 0 < stride m n k s t M := by
  have h (a : ℕ) : 0 < prodI a k :=
    lt_of_lt_of_le (by positivity) (pow_le_prodI a k)
  exact Nat.mul_pos (Nat.mul_pos hM (Nat.mul_pos (h m) (h n)))
    (prod_pos fun _ _ => lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..))

lemma identify (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    rough k (cell m n (i, j)) = Z m n k i j := by
  let c := cell m n (i, j)
  let d := c.gcd (Nat.lcmUpto k)
  let u := packet m n k (i, j)
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (by have := mem_Ioc.mp hi; omega)
  have he : c = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hs := spec k (packetPlus m n hi hj)
  apply RoughGrid.unique (spec k hc) (b := d * low k u)
  refine ⟨?_, fun v hv => (hv.of_dvd_right (Nat.gcd_dvd_right _ _)).mul_right
    (hs.2.1 v hv), hs.2.2⟩
  exact he.trans ((congrArg (d * ·) hs.1).trans (mul_assoc ..).symm)

lemma scale {z u : ℕ} (hz : 0 < z) (hu : u ≡ 1 [MOD M]) (hp : 0 < u)
    (hl : Nat.lcmUpto k ∣ M) : rough k (z * u) = rough k z * u := by
  have h := spec k hz
  have hc : u.Coprime (Nat.lcmUpto k) := (hu.of_dvd hl).gcd_eq.trans (Nat.coprime_one_left _)
  apply RoughGrid.unique (spec k (Nat.mul_pos hz hp)) (b := low k z)
  exact ⟨(congrArg (· * u) h.1).trans (mul_assoc ..), h.2.1, h.2.2.mul_left hc⟩

lemma parallel (hz : det s t x y = 0) (hd : M * x ∣ T) :
    ∃ u, 0 < u ∧ u ≡ 1 [MOD M] ∧ (x + s * T).gcd (y + t * T) = x.gcd y * u := by
  obtain ⟨v, hv⟩ := hd
  have he : t*x = s*y := by
    unfold det at hz
    have hh := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
    exact_mod_cast hh
  refine ⟨1 + M*(s*v), by omega, SymbolTrace.add _ (dvd_mul_right _ _), ?_⟩
  rw [hv, show x + s*(M*x*v) = x * (1 + M*(s*v)) by ring,
    show y + t*(M*x*v) = y * (1 + M*(s*v)) by
      calc
        _ = y + M*(t*x)*v := by ring
        _ = _ := by rw [he]; ring]
  exact Nat.gcd_mul_right _ _ _

lemma growth (hd : stride m n k s t M ∣ T) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    ∃ u, 0 < u ∧ u ≡ 1 [MOD M] ∧
      cell (m + s * T) (n + t * T) (i, j) = cell m n (i, j) * u := by
  have hx : m + i ∣ prodI m k := (dvd_mul_right _ _).trans (CrossCenter.remove m hi).symm.dvd
  have hs := (Nat.mul_dvd_mul_left M (hx.trans (dvd_mul_right _ (prodI n k)))).trans (base hd)
  by_cases hz : weight m n s t (i, j) = 0
  · unfold cell
    rw [add_right_comm m, add_right_comm n]
    exact parallel hz hs
  have hh : weight m n s t (i, j) ∣ T := by
    have h := dvd_prod_of_mem (fun z => max 1 (weight m n s t z))
      (mem_product.mpr ⟨hi,hj⟩ : (i, j) ∈ grid k)
    rw [max_eq_right (Nat.pos_of_ne_zero hz)] at h
    exact h.trans ((dvd_mul_left _ _).trans hd)
  refine ⟨1, by decide, Nat.ModEq.rfl, ?_⟩
  unfold cell
  rw [add_right_comm m, add_right_comm n, mul_one]
  exact preserve hh

theorem more (hl : Nat.lcmUpto k ∣ M) (hd : stride m n k s t M ∣ T)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    Z m n k i j ≤ Z (m + s * T) (n + t * T) k i j ∧
      Z (m + s * T) (n + t * T) k i j ≡ Z m n k i j [MOD M] := by
  obtain ⟨u, hp, hu, he⟩ := growth hd hi hj
  have hc : 0 < cell m n (i, j) := Nat.gcd_pos_of_pos_left _ (by have := mem_Ioc.mp hi; omega)
  rw [← identify _ _ hi hj, ← identify _ _ hi hj, he, scale hc hu hp hl]
  exact ⟨Nat.le_mul_of_pos_right _ hp, by simpa only [mul_one] using hu.mul_left (rough k _)⟩

theorem chosen (hl : Nat.lcmUpto k ∣ M) (hd : M ∣ T)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    T < Z (m+(m+i)*T) (n+(n+j)*T) k i j := by
  have hc : 0 < cell m n (i, j) := Nat.gcd_pos_of_pos_left _ (by have := mem_Ioc.mp hi; omega)
  have he : cell (m+(m+i)*T) (n+(n+j)*T) (i, j) = cell m n (i, j) * (1+T) := by
    change (m+(m+i)*T+i).gcd (n+(n+j)*T+j) = (m+i).gcd (n+j) * (1+T)
    rw [show m+(m+i)*T+i = (m+i)*(1+T) by ring, show n+(n+j)*T+j = (n+j)*(1+T) by ring]
    exact Nat.gcd_mul_right _ _ _
  rw [← identify _ _ hi hj, he, scale hc (SymbolTrace.add 1 hd) (by omega) hl]
  exact lt_of_lt_of_le (by omega : T < 1+T) (Nat.le_mul_of_pos_left _ (pos k hc))

end Erdos677.SymbolInflate
