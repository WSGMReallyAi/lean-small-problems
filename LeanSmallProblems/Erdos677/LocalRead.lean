module

public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 局部位置分配必须读到哪些整数

把总量和窗口需求都乘以 g²。位置 x 的未归一化质量可以读取一组整数和 g
的最大公因数。读数集合可依赖输入，只要求同一份记录给出同样的质量。
-/

@[expose] public section
namespace Erdos677.LocalRead
open Finset
abbrev Pay := ℕ → ℕ → ℚ
variable {g a k x y r l : ℕ} {S : Finset ℕ} {w : Pay}

def covers (k : ℕ) (w : Pay) :=
  ∀ g, 0 < g → ∀ a, lcmInterval a k ∣ g →
    ((lcmInterval a k : ℕ) : ℚ) ^ 2 ≤ ∑ x ∈ Ioc a (a + k), w g x

def bounded (w : Pay) :=
  (∀ g x, 0 ≤ w g x) ∧ ∀ g : ℕ, 0 < g → ∀ T : Finset ℕ,
    ∑ x ∈ T, w g x < 2 * (g : ℚ) ^ 2

def reads (w : Pay) (g x : ℕ) (S : Finset ℕ) :=
  ∀ h : ℕ, 0 < h → (∀ z ∈ S, z.gcd g = z.gcd h) → w g x = w h x

def near (x r : ℕ) := Icc (max 1 (x - r)) (x + r)

lemma same (S : Finset ℕ) (g : ℕ) {z : ℕ} (hz : z ∈ S) :
    z.gcd g = z.gcd (g.gcd (S.lcm id)) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (Nat.dvd_gcd (Nat.gcd_dvd_right ..)
      ((Nat.gcd_dvd_left _ _).trans (dvd_lcm (f := id) hz)))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left ..))

theorem compress (hb : bounded w) (hg : 0 < g) (hr : reads w g x S) :
    w g x < 2 * (g.gcd (S.lcm id) : ℚ) ^ 2 := by
  have hp := Nat.gcd_pos_of_pos_left (S.lcm id) hg
  rw [hr _ hp (fun _ hz => same S g hz)]
  simpa using hb.2 _ hp {x}

lemma apart (hy : y ∉ S) (hs : ∀ z ∈ S, 0 < z ∧ (z ∣ Nat.lcmUpto l ∨ y ≤ z + l ∧ z ≤ y + l)) :
    y.gcd (S.lcm id) ∣ Nat.lcmUpto l := by
  have h (z : ℕ) (hz : z ∈ S) : id z ≠ 0 := (hs z hz).1.ne'
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases he' : e = 0
  · simp [he']
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp he
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr h), Finset.factorization_lcm h,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he')] at h₂
  obtain ⟨z,hz,hd⟩ := h₂
  have h₃ : p ^ e ∣ z := (hp.pow_dvd_iff_le_factorization (h z hz)).mpr hd
  rcases (hs z hz).2 with hv|⟨hz₁,hz₂⟩
  · exact h₃.trans hv
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hz hy) with hw|hw
  · exact (Nat.dvd_sub h₁ h₃).trans (Cross.upto (by omega) (by omega))
  exact (Nat.dvd_sub h₃ h₁).trans (Cross.upto (by omega) (by omega))

theorem gap (hg : 0 < g) (hd : y ∣ g) (hy : y ∉ S)
    (hs : ∀ z ∈ S, 0 < z ∧ (z ∣ Nat.lcmUpto l ∨ y ≤ z + l ∧ z ≤ y + l)) :
    y * g.gcd (S.lcm id) ≤ Nat.lcmUpto l * g := by
  rw [← Nat.gcd_mul_lcm]
  have hh := Nat.dvd_gcd (Nat.gcd_dvd_left y (g.gcd (S.lcm id)))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right ..))
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.lcmUpto_pos _) (hh.trans (apart hy hs)))
    (Nat.le_of_dvd hg (Nat.lcm_dvd hd (Nat.gcd_dvd_left ..)))

theorem leakage (hb : bounded w) (hg : 0 < g) (hd : y ∣ g) (ha : a < y)
    (hr : reads w g x S) (hy : y ∉ S)
    (hs : ∀ z ∈ S, 0 < z ∧ (z ∣ Nat.lcmUpto l ∨ y ≤ z + l ∧ z ≤ y + l)) :
    ((a : ℚ) + 1) ^ 2 * w g x < 2 * ((Nat.lcmUpto l : ℚ) * g) ^ 2 := by
  have hd' : ((a : ℚ) + 1) * (g.gcd (S.lcm id) : ℚ) ≤ (Nat.lcmUpto l : ℚ) * g := by
    exact_mod_cast (Nat.mul_le_mul_right _ (show a + 1 ≤ y from ha)).trans (gap hg hd hy hs)
  calc
    _ < ((a : ℚ) + 1) ^ 2 * (2 * (g.gcd (S.lcm id) : ℚ) ^ 2) :=
      mul_lt_mul_of_pos_left (compress hb hg hr) (by positivity)
    _ = 2 * (((a : ℚ) + 1) * (g.gcd (S.lcm id) : ℚ)) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- 高处的每个真窗口里，至少一个记账位置必须读到整段。 -/
theorem complete (hb : bounded w) (hc : covers k w)
    (height : 2 * k * (Nat.lcmUpto l) ^ 2 < (a + 1) ^ 2)
    (S : ℕ → Finset ℕ) (hr : ∀ x ∈ Ioc a (a + k), reads w (lcmInterval a k) x (S x))
    (hs : ∀ x ∈ Ioc a (a + k), ∀ y ∈ Ioc a (a + k), ∀ z ∈ S x,
      0 < z ∧ (z ∣ Nat.lcmUpto l ∨ y ≤ z + l ∧ z ≤ y + l)) :
    ∃ x ∈ Ioc a (a + k), Ioc a (a + k) ⊆ S x := by
  by_contra! hn
  let g := lcmInterval a k
  have hg : 0 < g := lcmInterval_pos a k
  have hx (x : ℕ) (hx : x ∈ Ioc a (a + k)) :
      ((a : ℚ) + 1) ^ 2 * w g x ≤ 2 * ((Nat.lcmUpto l : ℚ) * g) ^ 2 := by
    obtain ⟨y,hy,hny⟩ := not_subset.mp (hn x hx)
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact (leakage hb hg (dvd_lcmInterval hl hu) hl (hr x hx) hny (hs x hx y hy)).le
  have ht : (2 : ℚ) * k * (Nat.lcmUpto l : ℚ) ^ 2 < ((a : ℚ) + 1) ^ 2 := by exact_mod_cast height
  have hsum := sum_le_card_nsmul _ _ _ hx
  rw [← mul_sum,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul] at hsum
  have hp := mul_le_mul_of_nonneg_left (hc g hg a dvd_rfl) (sq_nonneg ((a : ℚ) + 1))
  apply (mul_lt_mul_of_pos_right ht (by positivity : 0 < (g : ℚ) ^ 2)).not_ge
  exact (hp.trans hsum).trans_eq (by ring)

def base (k : ℕ) := Nat.lcmUpto (2 * k - 1)

def dataAt (k x r : ℕ) := insert (base k) (near x r)

/-- 即使允许额外读入一份与位置无关的基准，半径仍不能低于 k/2 取整。 -/
theorem radius (hb : bounded w) (hc : covers k w)
    (height : 2 * k * (base k) ^ 2 < (a + 1) ^ 2)
    (hr : ∀ x ∈ Ioc a (a + k), reads w (lcmInterval a k) x (dataAt k x r)) :
    k / 2 ≤ r := by
  by_contra! hn
  have ht : base k < a + 1 := by
    by_contra! h
    have hp : 1 ≤ 2 * k := by omega
    exact height.not_ge ((Nat.pow_le_pow_left h 2).trans (Nat.le_mul_of_pos_left _ hp))
  have hs : ∀ x ∈ Ioc a (a + k), ∀ y ∈ Ioc a (a + k), ∀ z ∈ dataAt k x r,
      0 < z ∧ (z ∣ base k ∨ y ≤ z + (2 * k - 1) ∧ z ≤ y + (2 * k - 1)) := by
    intro x hx y hy z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨Nat.lcmUpto_pos _,Or.inl dvd_rfl⟩
    simp only [mem_Ioc,near,mem_Icc] at hx hy hz
    exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
  obtain ⟨x,hx,h⟩ := complete (l := 2 * k - 1) hb hc height (fun x => dataAt k x r) hr hs
  have hk := mem_Ioc.mp hx
  have h₁ := h (mem_Ioc.mpr (show a < a + 1 ∧ a + 1 ≤ a + k by omega))
  have h₂ := h (mem_Ioc.mpr (show a < a + k ∧ a + k ≤ a + k by omega))
  simp only [dataAt,mem_insert,near,mem_Icc] at h₁ h₂
  omega

end Erdos677.LocalRead
