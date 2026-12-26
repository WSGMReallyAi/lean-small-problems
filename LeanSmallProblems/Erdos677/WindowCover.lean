module

public import LeanSmallProblems.Erdos677.WindowTerminal

/-!
# 一族局部余商的精确合并

令 xa = TU，yb = TV，U,V 互素。从每一对中消去 gcd(a,b) 后，
只要 X 的每个素因子都在某一对中同时避开 x、y，整族的 e 阶整除
就等价于 X^e 整除 U、V 的距离。允许任意指标族。
-/

@[expose] public section
namespace Erdos677.WindowCover
open Finset Period Alignment.Sieve Auxiliary

variable {ι : Type*} {x y a b : ι → ℕ} {T U V R e : ℕ}

theorem local_dvd {x y a b : ℕ} (ht : 0 < T)
    (hx : x * a = T * U) (hy : y * b = T * V)
    (hd : a.gcd b * R ∣ Nat.dist (T * U) (T * V)) :
    R ∣ x * y * Nat.dist U V := by
  have h : T ∣ x * y * a.gcd b := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [mul_right_comm,hx,mul_assoc]
      exact dvd_mul_right _ _
    · rw [mul_assoc,hy,mul_left_comm]
      exact dvd_mul_right _ _
  apply Nat.dvd_of_mul_dvd_mul_left ht
  rw [mul_left_comm,← Nat.dist_mul_left]
  exact (Nat.mul_dvd_mul_right h R).trans (by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left _ hd)

theorem cover_iff (ht : 0 < T) (hc : U.Coprime V)
    (hx : ∀ i, x i * a i = T * U) (hy : ∀ i, y i * b i = T * V)
    (hp : ∀ p : ℕ, p.Prime → p ∣ R → ∃ i, ¬ p ∣ x i ∧ ¬ p ∣ y i) :
    (∀ i, (a i).gcd (b i) * (R / R.gcd (y i)) ^ e ∣ Nat.dist (T*U) (T*V)) ↔
      R ^ e ∣ Nat.dist U V := by
  constructor
  · intro hall
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p f hp' hpf
    by_cases hf : f = 0
    · simp [hf]
    have hR := hp'.dvd_of_dvd_pow ((dvd_pow_self p hf).trans hpf)
    obtain ⟨i,hi,hj⟩ := hp p hp' hR
    have hxy := (hp'.coprime_iff_not_dvd.mpr hi).mul_right (hp'.coprime_iff_not_dvd.mpr hj)
    have hq : p ^ f ∣ (R / R.gcd (y i)) ^ e := by
      have hh := hp'.coprime_iff_not_dvd.mpr
        (show ¬ p ∣ R.gcd (y i) from fun h ↦ hj (h.trans (Nat.gcd_dvd_right _ _)))
      apply ((hh.pow_left f).pow_right e).dvd_of_dvd_mul_left
      rwa [← mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact (hxy.pow_left f).dvd_of_dvd_mul_left
      (hq.trans (local_dvd ht (hx i) (hy i) (hall i)))
  · intro h i
    have hg : (a i).gcd (b i) ∣ T := by
      have ht' := Nat.dvd_gcd
        (show (a i).gcd (b i) ∣ T*U by
          rw [← hx i]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
        (show (a i).gcd (b i) ∣ T*V by
          rw [← hy i]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
      rwa [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at ht'
    rw [Nat.dist_mul_left]
    exact Nat.mul_dvd_mul hg ((pow_dvd_pow_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) _).trans h)

variable {m n k : ℕ}

def weight (m n k : ℕ) :=
  ((loss m k).gcd (loss n k) * common m n k) * (coef m n k * coef n m k)

theorem weight_pos (m n k : ℕ) : 0 < weight m n k :=
  Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (loss_pos _ _))
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)))
    (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _))

theorem weight_left (m n k : ℕ) :
    prodI m k * coef n m k = weight m n k * gap m n k := by
  rw [gap_product,weight]
  ring

theorem weight_right (m n k : ℕ) :
    prodI n k * coef m n k = weight m n k * gap n m k := by
  rw [weight_left,weight,weight,Nat.gcd_comm (loss n k),common,common,
    Nat.gcd_comm (lcmInterval n k),mul_comm (coef n m k)]

theorem dist_bound (hk : 0 < k) :
    Nat.dist (gap m n k) (gap n m k) < (m+n+k+1)^k := by
  have hu (a b : ℕ) : gap a b k ≤ (a+k)^k := by
    have hl : lcmInterval a k ≤ prodI a k := by
      rw [← prod_Ioc_eq_prodI]
      exact Nat.le_of_dvd (prod_Ioc_pos _ _) (lcmInterval_dvd_prod _ _)
    exact (Nat.div_le_self _ _).trans (hl.trans (prodI_le_pow _ _))
  have hx := (hu m n).trans_lt
    (Nat.pow_lt_pow_left (show m+k < m+n+k+1 by omega) hk.ne')
  have hy := (hu n m).trans_lt
    (Nat.pow_lt_pow_left (show n+k < m+n+k+1 by omega) hk.ne')
  unfold Nat.dist
  omega

theorem large_iff (hk : 0 < k) (he : k ≤ e) :
    (m+n+k+1)^e ∣ Nat.dist (gap m n k) (gap n m k) ↔ lcmInterval m k = lcmInterval n k := by
  rw [← HeightProbe.dist_zero_iff]
  constructor
  · intro hd
    by_contra h
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    exact (dist_bound hk).not_ge ((Nat.pow_le_pow_right (by omega) he).trans hl)
  · intro h
    rw [h]
    exact dvd_zero _

end Erdos677.WindowCover
