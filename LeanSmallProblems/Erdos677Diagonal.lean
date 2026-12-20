module

public import LeanSmallProblems.Erdos677Packets

/-!
# Erdős 677 的对角线商

一对等长子段的首项相差 D，令 G 为 D 和左子段最小公倍数的最大公因数。
证明约去 G 后，剩余的商给出精确的端点同余。见 notes/erdos677-diagonal.md。
-/

@[expose] public section
namespace Erdos677.Diagonal
open Finset Packets

def common (D y l : ℕ) := D.gcd (lcmInterval y l)
def residual (D y l : ℕ) := D / common D y l
def band (a b l : ℕ) := (Ioc 0 l).image fun i ↦ (a + i,b + i)

theorem factor (D y l : ℕ) : common D y l * residual D y l = D :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem residual_dvd (D y l : ℕ) : residual D y l ∣ D :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private lemma in_band {m n a b D i : ℕ} (h : m + a = n + b + D) :
    cell m n (a+i,b+i) = D.gcd (n + b + i) := by
  simp only [cell,← add_assoc,h]
  rw [add_right_comm (n+b) D i,add_comm _ D,Nat.gcd_add_self_left]

/-- 对角线上所有格的公因数的最小公倍数恰为 G。 -/
theorem band_lcm {m n a b D : ℕ} (l : ℕ) (h : m + a = n + b + D) :
    (band a b l).lcm (cell m n) = common D (n+b) l := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    rw [in_band h]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (dvd_lcmInterval (by omega) (by omega)))
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨x,hx,hq⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he)
      (hd.trans (Nat.gcd_dvd_right D (lcmInterval (n+b) l)))
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    let i := x - (n+b)
    have hi : i ∈ Ioc 0 l := mem_Ioc.mpr (by unfold i; omega)
    have hz : (a+i,b+i) ∈ band a b l := mem_image.mpr ⟨i,hi,rfl⟩
    apply dvd_trans _ (Finset.dvd_lcm (f := cell m n) hz)
    rw [in_band h,show n + b + i = x by unfold i; omega]
    exact Nat.dvd_gcd (hd.trans (Nat.gcd_dvd_left _ _)) hq

/-- 原对角线商等于约化商乘一个整除 lcm(1,...,k) 的因子。 -/
theorem quotient {m n k a b D l : ℕ} (h : m + a = n + b + D)
    (ha : a + l ≤ k) (hb : b + l ≤ k) (hp : 0 < D) :
    D / (∏ z ∈ band a b l, packet m n k z) =
      residual D (n+b) l * (common D (n+b) l).gcd (Nat.lcmUpto k) := by
  have hs : band a b l ⊆ grid k := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_product.mpr ⟨mem_Ioc.mpr (by dsimp; omega),mem_Ioc.mpr (by dsimp; omega)⟩
  have hg : 0 < common D (n+b) l := Nat.gcd_pos_of_pos_left _ hp
  have hx := exact_product (m := m) (n := n) (H := k) le_rfl hs
    (A := common D (n+b) l)
    (fun _ hz ↦ (Finset.dvd_lcm (f := cell m n) hz).trans (band_lcm l h).dvd)
    (fun _ hd ↦ (band_lcm l h).symm.dvd.trans (Finset.lcm_dvd hd))
  have he : (∏ z ∈ band a b l, packet m n k z) *
      (residual D (n+b) l * (common D (n+b) l).gcd (Nat.lcmUpto k)) = D := by
    rw [hx,mul_left_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_comm,factor]
  exact Nat.div_eq_of_eq_mul_right (prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)) he.symm

private theorem cancel_block {x y D M : ℕ} (h : x = y + D) (hp : 0 < M)
    (l : ℕ) (hd : ∀ i, 0 < i → i ≤ l → y + i ∣ M)
    {A B : ℕ} (he : prodI x l * A = prodI y l * B) :
    A ≡ B [MOD D / D.gcd M] := by
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hc : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  induction l generalizing A B with
  | zero =>
    simp only [prodI,one_mul] at he
    exact he ▸ Nat.ModEq.refl _
  | succ l ih =>
    obtain ⟨z,hz⟩ := hd (l+1) (by omega) le_rfl
    have hv : D * v = q * M := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right D hp)
      rw [mul_assoc, show v * D.gcd M = M from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        mul_right_comm q,show q * D.gcd M = D from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    have hx : (x+l+1) * v = (y+l+1) * (v+q*z) := by
      rw [h,add_right_comm y D l,add_right_comm _ D 1,add_mul,hv,hz]
      ring
    have he' : prodI x l * (A * (v+q*z)) = prodI y l * (B*v) := by
      rw [prodI,prodI] at he
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < y+l+1)
      calc
        _ = ((y+l+1)*(v+q*z)) * (prodI x l*A) := by ring
        _ = ((x+l+1)*prodI x l*A)*v := by rw [← hx]; ring
        _ = _ := by rw [he]; ring
    have hh := ih (fun i hi hu ↦ hd i hi (by omega)) he'
    have hq : v+q*z ≡ v [MOD q] := by simp [Nat.ModEq]
    have hv' : A*v ≡ B*v [MOD q] := (hq.mul_left A).symm.trans hh
    rw [mul_comm A,mul_comm B] at hv'
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hv'

/-- 已知两子段的乘积之比后，约化商整除交叉系数之差。 -/
theorem compare {x y D l A B : ℕ} (h : x = y + D)
    (he : prodI x l * A = prodI y l * B) : A ≡ B [MOD residual D y l] :=
  cancel_block h (lcmInterval_pos y l) l
    (fun i hi hu ↦ dvd_lcmInterval (by omega) (by omega)) he

private lemma split (m t l : ℕ) : prodI m (t+l) = prodI m t * prodI (m+t) l := by
  induction l with
  | zero => simp [prodI]
  | succ l ih =>
    rw [← add_assoc,prodI,ih,prodI,← add_assoc m t l]
    ring

/-- 对所有偏移 +t，同时只需比较两端各 t 项。 -/
theorem plus {m n k d A B : ℕ} (h : m = n + d) (he : prodI m k * A = prodI n k * B)
    {t : ℕ} (ht : t ≤ k) :
    A * prodI m t ≡ B * prodI (n+(k-t)) t [MOD residual (d+t) n (k-t)] := by
  apply compare (x := m+t) (by omega)
  have hx := split m t (k-t)
  have hy := split n (k-t) t
  rw [Nat.add_sub_of_le ht] at hx
  rw [Nat.sub_add_cancel ht] at hy
  rw [hx,hy] at he
  linear_combination he

/-- 对所有偏移 -t 的端点同余。 -/
theorem minus {m n k d A B : ℕ} (h : m = n + d) (he : prodI m k * A = prodI n k * B)
    {t : ℕ} (ht : t ≤ k) (hd : t ≤ d) :
    A * prodI (m+(k-t)) t ≡ B * prodI n t [MOD residual (d-t) (n+t) (k-t)] := by
  apply compare (x := m) (by omega)
  have hx := split m (k-t) t
  have hy := split n t (k-t)
  rw [Nat.sub_add_cancel ht] at hx
  rw [Nat.add_sub_of_le ht] at hy
  rw [hx,hy] at he
  linear_combination he

end Erdos677.Diagonal
