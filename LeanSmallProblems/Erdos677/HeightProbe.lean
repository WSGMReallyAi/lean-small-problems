module

public import LeanSmallProblems.Erdos677.SieveHeight

/-!
# 高度条件与单个素数的有限精度检验

把两段乘积配上相反的周期损耗，约去公共部分后只剩两个有界的正整数。
任取一个素数，只需在已知的一侧赋值之外读取由高度决定的层数。
-/

@[expose] public section
namespace Erdos677.HeightProbe
open Period Alignment.Sieve
open scoped Nat

variable {m n k p e D : ℕ}

def X (m n k : ℕ) := loss n k * prodI m k

def Y (m n k : ℕ) := loss m k * prodI n k

def probe (m n k p e : ℕ) : Prop :=
  X m n k ≡ Y m n k [MOD p ^ ((Y m n k).factorization p + e)]

/-- 两个正整数都不超过模数时，只需额外补足公共乘数的赋值。 -/
theorem cancel {t u v w : ℕ} (hp : p.Prime) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ p ^ e) (hv' : v ≤ p ^ e) (hw : t.factorization p ≤ w)
    (hc : t * u ≡ t * v [MOD p ^ (w + e)]) : u = v := by
  have aux {a b : ℕ} (ha : 0 < a) (hb : b ≤ p ^ e)
      (h : t * a ≡ t * b [MOD p ^ (w + e)]) : b ≤ a := by
    by_contra! hlt
    have hd := h.dvd'
    have hs := Nat.sub_pos_of_lt hlt
    rw [← Nat.mul_sub, hp.pow_dvd_iff_le_factorization (Nat.mul_pos ht hs).ne',
      Nat.factorization_mul ht.ne' hs.ne', Finsupp.add_apply] at hd
    have he : p ^ e ∣ b-a := (hp.pow_dvd_iff_le_factorization hs.ne').mpr (by omega)
    have := Nat.le_of_dvd hs he
    omega
  exact Nat.le_antisymm (aux hv hu' hc.symm) (aux hu hv' hc)

theorem height {a G v Q : ℕ} (hk : 0 < k) (hG : 0 < G)
    (hv : lcmInterval a k = G * v) (ha : prodI a k ≤ D * ((k - 1)! * G))
    (he : D * Nat.lcmUpto k ≤ k * Q) : v ≤ Q := by
  have hl : k ! * lcmInterval a k ≤ Nat.lcmUpto k * prodI a k := by
    rw [prodI_eq_factorial_mul_choose,mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd
      (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) (interval_dvd a k))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos k) hG)
  calc
    k ! * G * v = k ! * lcmInterval a k := by rw [mul_assoc,hv]
    _ ≤ _ := hl
    _ ≤ _ := Nat.mul_le_mul_left _ ha
    _ = D * Nat.lcmUpto k * ((k - 1)! * G) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he
    _ = k ! * G * Q := by rw [← Nat.mul_factorial_pred hk.ne']; ring

theorem of_eq (he : lcmInterval m k = lcmInterval n k) (p e : ℕ) : probe m n k p e := by
  unfold probe X Y
  rw [← recover,← recover,he,mul_left_comm]

/-- 允许任何共同的高度放大因子 D，所需精度也随之变化。 -/
theorem test (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime)
    (ha : prodI m k ≤ D * ((k - 1)! * common m n k))
    (he : D * Nat.lcmUpto k ≤ k * p ^ e) :
    lcmInterval m k = lcmInterval n k ↔ probe m n k p e := by
  refine ⟨fun h ↦ of_eq h p e, ?_⟩
  intro hc
  let G := common m n k
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos m k)
  obtain ⟨u,hu⟩ : G ∣ lcmInterval m k := Nat.gcd_dvd_left _ _
  obtain ⟨v,hv⟩ : G ∣ lcmInterval n k := Nat.gcd_dvd_right _ _
  have hu₀ : 0 < u := Nat.pos_of_mul_pos_left (show 0 < G*u by
    rw [← hu]; exact lcmInterval_pos _ _)
  have hv₀ : 0 < v := Nat.pos_of_mul_pos_left (show 0 < G*v by
    rw [← hv]; exact lcmInterval_pos _ _)
  have hn := (prodI_le_pow n k).trans ((Nat.pow_le_pow_left
    (by omega : n+k ≤ m+1) _).trans (pow_le_prodI m k))
  have hu' := height hk hG hu ha he
  have hv' := height hk hG hv (hn.trans ha) he
  let t := loss m k * loss n k * G
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos (loss_pos _ _) (loss_pos _ _)) hG
  have hX : X m n k = t*u := by rw [X,← recover,hu]; unfold t; ring
  have hY : Y m n k = t*v := by rw [Y,← recover,hv]; unfold t; ring
  rw [probe,hX,hY] at hc
  have hw : t.factorization p ≤ (t*v).factorization p := by
    rw [Nat.factorization_mul ht.ne' hv₀.ne',Finsupp.add_apply]
    omega
  rw [hu,hv,cancel hp ht hu₀ hv₀ hu' hv' hw hc]

private lemma necessary (hk : 0 < k) (he : lcmInterval m k = lcmInterval n k) :
    prodI m k ≤ (k - 1)! * common m n k := by
  have hh := prod_le_of_lcmInterval_eq hk he
  rw [prod_Ioc_eq_prodI] at hh
  rw [common,he,Nat.gcd_self]
  exact hh

theorem weak_at (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime)
    (he : 2 ^ k * Nat.lcmUpto k ≤ k * p ^ e) :
    lcmInterval m k = lcmInterval n k ↔
      (m + 1) ^ k ≤ (k - 1)! * common m n k ∧ probe m n k p e := by
  refine ⟨fun h ↦ ⟨(pow_le_prodI m k).trans (necessary hk h),of_eq h p e⟩, ?_⟩
  rintro ⟨ha,hc⟩
  apply (test hk hm hp ?_ he).mpr hc
  apply (prodI_le_pow m k).trans
  apply (Nat.pow_le_pow_left (show m+k ≤ 2*(m+1) by omega) k).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ha

theorem strong_at (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime)
    (he : Nat.lcmUpto k ≤ k * p ^ e) :
    lcmInterval m k = lcmInterval n k ↔
      prodI m k ≤ (k - 1)! * common m n k ∧ probe m n k p e := by
  refine ⟨fun h ↦ ⟨necessary hk h,of_eq h p e⟩, ?_⟩
  rintro ⟨ha,hc⟩
  exact (test hk hm hp (D := 1) (by simpa using ha) (by simpa using he)).mpr hc

private lemma precision (hk : 0 < k) (hp : p.Prime) {j : ℕ} (hj : j ≤ e) :
    2 ^ j ≤ k * p ^ e :=
  ((Nat.pow_le_pow_left hp.two_le j).trans (Nat.pow_le_pow_right hp.pos hj)).trans
    (Nat.le_mul_of_pos_left _ hk)

theorem weak_precision (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime) (hb : 3 * k ≤ e) :
    lcmInterval m k = lcmInterval n k ↔
      (m + 1) ^ k ≤ (k - 1)! * common m n k ∧ probe m n k p e := by
  apply weak_at hk hm hp
  apply (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow k)).trans
  rw [← mul_pow, show 2 * 4 = 2 ^ 3 by decide, ← pow_mul]
  exact precision hk hp hb

theorem strong_precision (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime) (hb : 2 * k ≤ e) :
    lcmInterval m k = lcmInterval n k ↔
      prodI m k ≤ (k - 1)! * common m n k ∧ probe m n k p e := by
  apply strong_at hk hm hp
  apply (lcmUpto_le_four_pow k).trans
  rw [show 4 = 2 ^ 2 by decide,← pow_mul]
  exact precision hk hp hb

theorem weak_iff (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime) :
    lcmInterval m k = lcmInterval n k ↔
      (m + 1) ^ k ≤ (k - 1)! * common m n k ∧ probe m n k p (3 * k + 1) :=
  weak_precision hk hm hp (by omega)

theorem strong_iff (hk : 0 < k) (hm : n + k ≤ m) (hp : p.Prime) :
    lcmInterval m k = lcmInterval n k ↔
      prodI m k ≤ (k - 1)! * common m n k ∧ probe m n k p (2 * k + 1) :=
  strong_precision hk hm hp (by omega)

end Erdos677.HeightProbe
