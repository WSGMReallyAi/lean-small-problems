module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 高层公因数的余因子区间筛

把公因数 d 大于 h 的格子写成 (ud,vd)，其中 u,v 互素。
每个余因子对只贡献一段连续 d，所有区间共享低层 L_h。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset Period

variable {m n k h s t d u v : ℕ} {S : Finset (ℕ × ℕ)}

def low (m n h : ℕ) (z : ℕ × ℕ) : ℕ := max h (max (m / z.1) (n / z.2))

def high (m n k : ℕ) (z : ℕ × ℕ) : ℕ := min ((m+k) / z.1) ((n+k) / z.2)

def factor (m n k h : ℕ) (z : ℕ × ℕ) : ℕ :=
  (high m n k z).choose (high m n k z - low m n h z)

def block (m n k h : ℕ) (z : ℕ × ℕ) : ℕ :=
  lcmInterval (low m n h z) (high m n k z - low m n h z)

theorem factor_pos (m n k h : ℕ) (z : ℕ × ℕ) : 0 < factor m n k h z :=
  Nat.choose_pos (Nat.sub_le _ _)

theorem mem (hu : 0 < u) (hv : 0 < v) :
    low m n h (u,v) < d ∧ d ≤ high m n k (u,v) ↔
    h < d ∧ u*d ∈ Ioc m (m+k) ∧ v*d ∈ Ioc n (n+k) := by
  simp only [low,high,max_lt_iff,le_min_iff,mem_Ioc,← mul_comm d,
    ← Nat.div_lt_iff_lt_mul hu,← Nat.div_lt_iff_lt_mul hv,
    ← Nat.le_div_iff_mul_le hu,← Nat.le_div_iff_mul_le hv]
  tauto

theorem width (m n k h : ℕ) (z : ℕ × ℕ) : high m n k z - low m n h z ≤ k := by
  unfold high low
  by_cases hu : z.1 = 0
  · simp [hu]
  have h₁ := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hu)).mp
    (Nat.lt_succ_self (m / z.1))
  have h₂ : (m+k) / z.1 < m / z.1 + 1 + k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hu), add_mul]
    exact Nat.add_lt_add_of_lt_of_le h₁ (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hu))
  omega

/-- 低层损耗至少为首段的损耗。每段另需的因子可以取一个二项式系数。 -/
theorem interval_dvd (a r : ℕ) : lcmInterval a r ∣ Nat.lcmUpto r * (a+r).choose r := by
  apply Nat.dvd_of_mul_dvd_mul_left (loss_pos 0 r)
  have hl := recover 0 r
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one] at hl
  rw [← mul_assoc, hl, ← prodI_eq_factorial_mul_choose, ← recover]
  exact Nat.mul_dvd_mul_right (minimal_loss a r) _

theorem block_dvd (hk : k ≤ h) (z : ℕ × ℕ) :
    block m n k h z ∣ Nat.lcmUpto h * factor m n k h z := by
  unfold block factor
  apply (interval_dvd _ _).trans
  apply Nat.mul_dvd_mul (Nat.lcmUpto_dvd_lcmUpto ((width _ _ _ _ _).trans hk))
  rcases le_total (low m n h z) (high m n k z) with hle|hle
  · rw [Nat.add_sub_of_le hle]
  · simp [Nat.sub_eq_zero_of_le hle]

/-- 所有高层区间只需一次低层最小公倍数。 -/
def sieve (m n k h : ℕ) (S : Finset (ℕ × ℕ)) :=
  (Nat.lcmUpto h).lcm (S.lcm (block m n k h))

theorem sieve_dvd (hk : k ≤ h) :
    sieve m n k h S ∣ Nat.lcmUpto h * S.lcm (factor m n k h) := by
  apply Nat.lcm_dvd (dvd_mul_right _ _)
  apply Finset.lcm_dvd
  exact fun z hz ↦ (block_dvd hk z).trans (Nat.mul_dvd_mul_left _ (Finset.dvd_lcm hz))

theorem sieve_pos (m n k h : ℕ) (S : Finset (ℕ × ℕ)) : 0 < sieve m n k h S := by
  apply Nat.lcm_pos (Nat.lcmUpto_pos _)
  exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ ↦ (lcmInterval_pos _ _).ne')

theorem sieve_le (hk : k ≤ h) :
    sieve m n k h S ≤ 4 ^ h * ∏ z ∈ S, factor m n k h z := by
  have hv := (sieve_dvd (m := m) (n := n) (S := S) hk).trans
    (Nat.mul_dvd_mul_left _ (Finset.lcm_dvd_prod _ _))
  have hp := Nat.mul_pos (Nat.lcmUpto_pos h) (prod_pos (s := S) fun z _ ↦ factor_pos m n k h z)
  exact (Nat.le_of_dvd hp hv).trans (Nat.mul_le_mul_right _ (lcmUpto_le_four_pow _))

theorem outside
    (hc : ∀ u v d : ℕ, 0 < u → 0 < v → u.Coprime v → h < d → u*d ∈ Ioc m (m+k) →
      v*d ∈ Ioc n (n+k) → t*u ≠ s*v → (u,v) ∈ S) :
    ∀ x ∈ Ioc m (m+k), ∀ y ∈ Ioc n (n+k), t*x ≠ s*y → x.gcd y ∣ sieve m n k h S := by
  intro x hx y hy hne
  have hx' := Nat.zero_lt_of_lt (mem_Ioc.mp hx).1
  have hy' := Nat.zero_lt_of_lt (mem_Ioc.mp hy).1
  have hg := Nat.gcd_pos_of_pos_left y hx'
  rcases le_or_gt (x.gcd y) h with hl|hl
  · apply dvd_trans _ (Nat.dvd_lcm_left _ _)
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval hg (by simpa using hl)
  let u := x / x.gcd y
  let v := y / x.gcd y
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left _ hx') hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right _ hy') hg
  have he : u*x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he' : v*x.gcd y = y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₁ := he.symm ▸ hx
  have h₂ := he'.symm ▸ hy
  have h₃ : t*u ≠ s*v := by
    intro h
    have hh := congrArg (· * x.gcd y) h
    rw [mul_assoc,mul_assoc,he,he'] at hh
    exact hne hh
  have hS := hc u v _ hu hv (Nat.coprime_div_gcd_div_gcd hg) hl h₁ h₂ h₃
  obtain ⟨ha,hb⟩ := (mem hu hv).mpr ⟨hl,h₁,h₂⟩
  apply dvd_trans _ (Nat.dvd_lcm_right _ _)
  apply dvd_trans _ (Finset.dvd_lcm (f := block m n k h) hS)
  exact dvd_lcmInterval ha (by omega)

theorem upper (hk : k ≤ h) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hc : ∀ u v d : ℕ, 0 < u → 0 < v → u.Coprime v → h < d → u*d ∈ Ioc m (m+k) →
      v*d ∈ Ioc n (n+k) → (u,v) ∈ S) :
    lcmInterval m k ≤ 4 ^ h * ∏ z ∈ S, factor m n k h z := by
  apply le_trans _ (sieve_le hk)
  apply Nat.le_of_dvd (sieve_pos _ _ _ _ _)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hq
  by_cases he : e = 0
  · simp [he]
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hq
  obtain ⟨y,hy,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) (hq.trans hd)
  apply (Nat.dvd_gcd h₁ h₂).trans
  exact outside (t := 1) (s := 0) (fun u v d hu hv hcop hh hx hy _ ↦
    hc u v d hu hv hcop hh hx hy) x hx y hy
    (by simpa using (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1).ne')

/-- 仅保留非对齐、互素且有实际贡献的余因子对。 -/
def pairs (m n k h s t : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 ((m+k)/(h+1)) ×ˢ Ioc 0 ((n+k)/(h+1))).filter fun z ↦
    z.1.Coprime z.2 ∧ t*z.1 ≠ s*z.2 ∧ low m n h z < high m n k z

theorem mem_pairs :
    (u,v) ∈ pairs m n k h s t ↔ 0 < u ∧ 0 < v ∧ u.Coprime v ∧ t*u ≠ s*v ∧
    ∃ d : ℕ, h < d ∧ u*d ∈ Ioc m (m+k) ∧ v*d ∈ Ioc n (n+k) := by
  simp only [pairs,mem_filter,mem_product,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hu,_⟩,⟨hv,_⟩⟩,hc,hne,hl⟩
    refine ⟨hu,hv,hc,hne,high m n k (u,v),?_⟩
    simpa only [mem_Ioc] using (mem hu hv).mp ⟨hl,le_rfl⟩
  rintro ⟨hu,hv,hc,hne,d,hh,hx,hy⟩
  have hz := (mem hu hv).mpr
    ⟨hh,mem_Ioc.mpr hx,mem_Ioc.mpr hy⟩
  exact ⟨⟨⟨hu,(Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr
    ((Nat.mul_le_mul_left u hh).trans hx.2)⟩,
    ⟨hv,(Nat.le_div_iff_mul_le (by omega : 0 < h+1)).mpr
      ((Nat.mul_le_mul_left v hh).trans hy.2)⟩⟩,hc,hne,hz.1.trans_le hz.2⟩

/-- 给定 h，筛出的最小公倍数恰为非对齐格公因数与 L_h 的最小公倍数。 -/
theorem exact {N : ℕ} :
    sieve m n k h (pairs m n k h s t) ∣ N ↔ Nat.lcmUpto h ∣ N ∧
    ∀ x ∈ Ioc m (m+k), ∀ y ∈ Ioc n (n+k), t*x ≠ s*y → x.gcd y ∣ N := by
  constructor
  · intro hn
    refine ⟨(Nat.dvd_lcm_left _ _).trans hn,fun x hx y hy hne ↦ ?_⟩
    apply dvd_trans _ hn
    apply outside _ x hx y hy hne
    exact fun u v d hu hv hc hh hx hy hne ↦
      mem_pairs.mpr ⟨hu,hv,hc,hne,d,hh,hx,hy⟩
  rintro ⟨h₁,h₂⟩
  apply Nat.lcm_dvd h₁
  apply Finset.lcm_dvd
  rintro ⟨u,v⟩ hz
  obtain ⟨hu,hv,hc,hne,_⟩ := mem_pairs.mp hz
  unfold block lcmInterval
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hd
  obtain ⟨hh,hx,hy⟩ := (mem hu hv).mp
    (show low m n h (u,v) < d ∧ d ≤ high m n k (u,v) from ⟨ha, by omega⟩)
  have hn : t*(u*d) ≠ s*(v*d) := by
    rw [← mul_assoc,← mul_assoc]
    exact fun he ↦ hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) he)
  have he := h₂ _ hx _ hy hn
  rw [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at he
  exact he

end Erdos677.Alignment.Sieve
