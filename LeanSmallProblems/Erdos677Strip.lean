module

public import LeanSmallProblems.Erdos677Joint

/-!
# Erdős 677 的中心带下界

对每个半宽 j，估计偏移绝对值不超过 j 的全部互素因子的乘积。
-/

@[expose] public section
namespace Erdos677.Recurrence
open Finset Diagonal Packets
open scoped Nat

def strip (k j : ℕ) := (grid k).filter fun z ↦ z.1 ≤ z.2+j ∧ z.2 ≤ z.1+j

def weight (m n k j : ℕ) := ∏ z ∈ strip k j, packet m n k z

def window (d j : ℕ) := ∏ i ∈ Ioc (d-j-1) (d+j), i

def odds : ℕ → ℕ
  | 0 => 1
  | j+1 => (2*j+3) * odds j

def coeffs (k : ℕ) : ℕ → ℕ
  | 0 => k
  | j+1 => (k^2 - (j+1)^2) * coeffs k j

private lemma window_pos {d j : ℕ} : 0 < window d j :=
  prod_pos fun _ hi ↦ Nat.zero_lt_of_lt (mem_Ioc.mp hi).1

private lemma win_zero {d : ℕ} (hd : 0 < d) : window d 0 = d := by
  have h : Ioc (d-0-1) (d+0) = {d} := by ext; simp; omega
  rw [window,h,prod_singleton]

private lemma win_step {d j : ℕ} (hj : j + 1 < d) :
    window d (j+1) = (d^2 - (j+1)^2) * window d j := by
  have h : Ioc (d-(j+1)-1) (d+(j+1)) =
      insert (d+(j+1)) (insert (d-(j+1)) (Ioc (d-j-1) (d+j))) := by
    ext
    simp only [mem_Ioc,mem_insert]
    omega
  have h₁ : d+(j+1) ∉ insert (d-(j+1)) (Ioc (d-j-1) (d+j)) := by simp; omega
  have h₂ : d-(j+1) ∉ Ioc (d-j-1) (d+j) := by simp; omega
  have he : d^2 - (j+1)^2 = (d+(j+1)) * (d-(j+1)) := by
    zify [hj.le, Nat.pow_le_pow_left hj.le 2]
    ring
  unfold window
  rw [h,prod_insert h₁,prod_insert h₂,he,mul_assoc]

private lemma common_dvd {m n k a b D l j : ℕ} (h : m + a = n + b + D)
    (ha : a + l ≤ k) (hb : b + l ≤ k) (ha' : a ≤ j) (hb' : b ≤ j) :
    common D (n+b) l ∣ Nat.lcmUpto k * weight m n k j := by
  rw [← band_lcm l h]
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hh : (a+i,b+i) ∈ strip k j := by
    simp only [strip,grid,mem_filter,mem_product,mem_Ioc]
    omega
  exact (cell_dvd m n k _).trans (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hh))

/-- 所有差值同时整除余项乘以带内因子和一个公共的小素数幂因子。 -/
theorem window_dvd {m n k d A B j : ℕ} (hm : m = n + d) (hk : k ≤ d)
    (he : prodI m k * A = prodI n k * B) (hj : j < k) :
    window d j ∣ (2*j)! * (Nat.lcmUpto k * weight m n k j) * (E m n k A B j).natAbs := by
  let Z := (E m n k A B j).natAbs
  let W := Nat.lcmUpto k * weight m n k j
  have h : lcmInterval (d-j-1) (2*j+1) ∣ W * Z := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    change i ∣ W * Z
    rcases le_total d i with h₁ | h₁
    · let t := i-d
      have ht : t ≤ j := by unfold t; omega
      have hv : residual (d+t) n (k-t) ∣ Z := by
        simpa [Z] using Int.natAbs_dvd_natAbs.mpr (plus_dvd hm he (ht.trans hj.le) ht)
      have hw : common (d+t) (n+0) (k-t) ∣ W :=
        common_dvd (a := t) (b := 0) (by omega) (by omega) (by omega) ht (by omega)
      rw [add_zero] at hw
      have hh := Nat.mul_dvd_mul hw hv
      rwa [factor,show d+t=i by unfold t; omega] at hh
    · let t := d-i
      have ht : t ≤ j := by unfold t; omega
      have hv : residual (d-t) (n+t) (k-t) ∣ Z := by
        simpa [Z] using Int.natAbs_dvd_natAbs.mpr
          (minus_dvd hm he (ht.trans hj.le) (by omega) ht)
      have hw : common (d-t) (n+t) (k-t) ∣ W :=
        common_dvd (a := 0) (b := t) (by omega) (by omega) (by omega) (by omega) ht
      have hh := Nat.mul_dvd_mul hw hv
      rwa [factor,show d-t=i by unfold t; omega] at hh
  have hh := (prod_dvd_factorial_mul_lcmInterval' (Nat.succ_pos (2*j)) (d-j-1)).trans
    (Nat.mul_dvd_mul_left _ h)
  rw [Nat.succ_sub_one,show d-j-1+(2*j).succ=d+j by omega,← mul_assoc] at hh
  exact hh

private theorem init_bound {m n k A B : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) (hk : 0 < k) :
    (E m n k A B 0).natAbs * (m+n+k+1) ≤ (A+B) * k * (m-n) := by
  have h₀ := positive hm hab he hk
  have h₁ : 0 ≤ E m n k A B 1 := by
    by_cases hu : k = 1
    · rw [← hu,last_zero he]
    exact (positive hm hab he (by omega : 1 < k)).le
  zify
  rw [abs_of_nonneg h₀.le,Nat.cast_sub (by omega : n ≤ m)]
  simp only [E,err,f,center] at h₁ ⊢
  linear_combination h₁

private theorem one_step {m n k A B j : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) (hj : j + 1 < k) :
    (2*j+3) * (m+n+k+1) * (E m n k A B (j+1)).natAbs ≤
      (k^2-(j+1)^2) * ((m-n)^2-(j+1)^2) * (E m n k A B j).natAbs := by
  have hk : (j+1)^2 ≤ k^2 := Nat.pow_le_pow_left hj.le _
  have hd : (j+1)^2 ≤ (m-n)^2 := Nat.pow_le_pow_left (by omega) _
  zify [hk,hd,show n ≤ m by omega]
  rw [abs_of_nonneg (positive hm hab he hj).le,
      abs_of_nonneg (positive hm hab he (by omega : j < k)).le]
  exact ratio_bound hm hab he hj

theorem window_upper {m n k A B j : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) (hj : j < k) :
    (E m n k A B j).natAbs * odds j * (m+n+k+1) ^ (j+1) ≤
      (A+B) * coeffs k j * window (m-n) j := by
  induction j with
  | zero =>
    rw [win_zero (by omega : 0 < m-n),odds,coeffs,mul_one,pow_one]
    exact init_bound hm hab he hj
  | succ j ih =>
    have hlo := Nat.mul_le_mul_right (odds j * (m+n+k+1) ^ (j+1)) (one_step hm hab he hj)
    have hhi := Nat.mul_le_mul_left ((k^2-(j+1)^2) * ((m-n)^2-(j+1)^2)) (ih (by omega))
    rw [odds,coeffs,win_step (by omega : j+1 < m-n),pow_succ _ (j+1)]
    rw [← mul_assoc] at hlo
    exact le_trans (by convert hlo using 1; ring) (by convert hhi using 1 <;> ring)


/-- 每个半宽 j 的中心带均有统一的乘积下界。 -/
theorem strip_bound {m n k A B : ℕ} (hm : n + k ≤ m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) {j : ℕ} (hj : j < k) :
    odds j * (m+n+k+1) ^ (j+1) ≤
      (A+B) * coeffs k j * (2*j)! * Nat.lcmUpto k * weight m n k j := by
  have hp : 0 < (E m n k A B j).natAbs := Int.natAbs_pos.mpr (positive hm hab he hj).ne'
  have hw := window_dvd (d := m-n) (by omega : m = n + (m-n)) (by omega) he hj
  have hw' : 0 < weight m n k j :=
    prod_pos fun _ hz ↦ packet_pos _ _ _ (mem_filter.mp hz).1
  have hl := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.lcmUpto_pos _) hw')) hp) hw
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← mul_assoc _ (odds j)]
  apply (window_upper hm hab he hj).trans
  apply (Nat.mul_le_mul_left _ hl).trans
  exact le_of_eq (by ring)

/-- 原问题的单向推广。只用区间的长度与起点，不需要预先知道乘积比。 -/
theorem strip_uniform {m n k r : ℕ} (hm : n + k ≤ m) (hr : k ≤ r)
    (hd : lcmInterval m r ∣ lcmInterval n k) {j : ℕ} (hj : j < k) :
    odds j * (m+n+k+1) ^ (j+1) ≤
      2 * Nat.lcmUpto k * coeffs k j * (2*j)! * Nat.lcmUpto k * weight m n k j := by
  obtain ⟨A,B,_,hab,hb,he⟩ := small_ratio (by omega) hm hr hd
  have hh := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  apply (strip_bound hm hab he hj).trans
  gcongr
  omega

/-- 起点与间距的联系。 -/
theorem height_gap {m n k r d : ℕ} (hm : m = n + d) (hk : 0 < k)
    (hd : k ≤ d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    m+n+k+1 ≤ 2 * Nat.lcmUpto k * k * d := by
  obtain ⟨A,B,_,hab,hb,h⟩ := small_ratio hk (by omega) hr he
  have h₀ : 0 < (E m n k A B 0).natAbs := Int.natAbs_pos.mpr
    (positive (by omega) hab h hk).ne'
  have h₁ := init_bound (by omega) hab h hk
  rw [show m-n=d by omega] at h₁
  have hh := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
  exact (Nat.le_mul_of_pos_left _ h₀).trans (h₁.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

/-- 紧邻两条对角线的商联合受到第一余项的限制。 -/
theorem neighbor_bound {m n k r d : ℕ} (hm : m = n + d) (hk : 2 ≤ k)
    (hd : k ≤ d) (hr : k ≤ r) (he : lcmInterval m r ∣ lcmInterval n k) :
    3 * (m+n+k+1) * residual (d-1) (n+1) (k-1) * residual (d+1) n (k-1) ≤
      2 * (k^2-1) * (d^2-1) * Nat.lcmUpto k := by
  obtain ⟨A,B,_,hab,hb,h⟩ := small_ratio (by omega) (by omega) hr he
  let u := residual (d-1) (n+1) (k-1)
  let v := residual (d+1) n (k-1)
  let e := (E m n k A B 1).natAbs
  have hu : u ∣ e := by
    simpa [u,e] using Int.natAbs_dvd_natAbs.mpr
      (minus_dvd hm h (by omega : 1 ≤ k) (by omega) le_rfl)
  have hv : v ∣ e := by
    simpa [v,e] using Int.natAbs_dvd_natAbs.mpr
      (plus_dvd hm h (by omega : 1 ≤ k) le_rfl)
  have hg : u.gcd v ∣ 2 := by
    have h₁ : u.gcd v ∣ d-1 := (Nat.gcd_dvd_left _ _).trans (residual_dvd _ _ _)
    have h₂ : u.gcd v ∣ d+1 := (Nat.gcd_dvd_right _ _).trans (residual_dvd _ _ _)
    rw [show 2 = d+1-(d-1) by omega]
    exact Nat.dvd_sub h₂ h₁
  have hep : 0 < e := Int.natAbs_pos.mpr (positive (by omega) hab h (by omega : 1 < k)).ne'
  have hw : u*v ≤ 2*e := by
    apply Nat.le_of_dvd (by positivity)
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul hg (Nat.lcm_dvd hu hv)
  have h₀ : (E m n k A B 0).natAbs ≤ Nat.lcmUpto k := by
    have := Nat.le_of_dvd (Nat.lcmUpto_pos _) hb
    simp only [E,err,f,mul_one]
    omega
  have h₁ := one_step (by omega) hab h (by omega : 0+1 < k)
  rw [show m-n=d by omega] at h₁
  simp only [zero_add,one_pow,mul_zero] at h₁
  rw [mul_assoc (3 * _) (residual _ _ _) (residual _ _ _)]
  calc
    _ ≤ 3 * (m+n+k+1) * (2*e) := Nat.mul_le_mul_left _ hw
    _ = 2 * (3 * (m+n+k+1) * e) := by ring
    _ ≤ 2 * ((k^2-1) * (d^2-1) * Nat.lcmUpto k) :=
      Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ h₀))
    _ = _ := by ring

end Erdos677.Recurrence
