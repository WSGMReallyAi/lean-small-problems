module

public import LeanSmallProblems.Erdos677.DirectionWidth

/-!
# 倒数筛的全部低频例外共用一个方向

若某个非零整数线性形式在整个格表上绝对值小于 D，
所有不小于 D 的最大公因数对应同一个既约方向，且正好组成一个整数区间。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Alignment.Sieve

variable {m n k D c u v i j r s : ℕ} {a b : ℤ}

/-- 使用整数绝对值给出整个格表上的严格界。 -/
def shortFrequency (m n k D : ℕ) (a b : ℤ) : Prop :=
  |a * m + b * n| + (|a| + |b|) * k < (D : ℤ)

/-- 这一步适用于任意共同约数，尚不要求最大公因数或互素性。 -/
theorem sieve_lock (hs : shortFrequency m n k D a b) (hc : D ≤ c)
    (hi : 1 ≤ i ∧ i ≤ k) (hj : 1 ≤ j ∧ j ≤ k)
    (hx : u * c = m + i) (hy : v * c = n + j) : a * u + b * v = 0 := by
  have h₁ : |a * (i : ℤ) + b * j| ≤ (|a| + |b|) * k := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, Int.abs_natCast, Int.abs_natCast, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hi.2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hj.2) (abs_nonneg _))
  have h₂ : |(a * (u : ℤ) + b * v) * c| < (D : ℤ) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, hx, hy,
      Nat.cast_add, Nat.cast_add, mul_add, mul_add, add_add_add_comm]
    exact lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add le_rfl h₁)) hs
  by_contra hn
  rw [abs_mul, Int.abs_natCast] at h₂
  exact (Int.ofNat_le.mpr hc).not_gt (lt_of_le_of_lt
    (le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.one_le_abs hn)) h₂)

theorem sieve_lock_mem (hs : shortFrequency m n k D a b) (hc : D ≤ c)
    (hx : u * c ∈ Ioc m (m + k)) (hy : v * c ∈ Ioc n (n + k)) : a * u + b * v = 0 := by
  rw [mem_Ioc] at hx hy
  exact sieve_lock (i := u*c-m) (j := v*c-n) hs hc (by omega) (by omega) (by omega) (by omega)

/-- 非零线性形式的两组既约非负整数解相同。 -/
theorem sieve_lock_unique (hab : a ≠ 0 ∨ b ≠ 0)
    (h₁ : a * u + b * v = 0) (h₂ : a * r + b * s = 0)
    (huv : u.Coprime v) (hrs : r.Coprime s) : u = r ∧ v = s := by
  have he : u * s = v * r := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, Nat.cast_mul]
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (s : ℤ) * h₁ - (v : ℤ) * h₂
    · apply mul_left_cancel₀ hb
      linear_combination (u : ℤ) * h₂ - (r : ℤ) * h₁
  constructor
  · apply Nat.dvd_antisymm
    · exact huv.dvd_of_dvd_mul_left (he ▸ dvd_mul_right u s)
    · exact hrs.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left r v)
  · apply Nat.dvd_antisymm
    · exact huv.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_right v r)
    · exact hrs.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left s u)

/-- 实际出现的不同最大公因数，保留 c ≥ D 的整个尾部。 -/
def sieveTail (m n k D : ℕ) : Finset ℕ :=
  (((Ioc m (m + k)) ×ˢ (Ioc n (n + k))).image fun w ↦ w.1.gcd w.2).filter (D ≤ ·)

theorem mem_sieveTail :
    c ∈ sieveTail m n k D ↔ D ≤ c ∧ ∃ u v : ℕ, u.Coprime v ∧
      u*c ∈ Ioc m (m + k) ∧ v*c ∈ Ioc n (n + k) := by
  rw [sieveTail, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨⟨x,y⟩,hxy,rfl⟩,hc⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hg := Nat.gcd_pos_of_pos_left y (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1)
    refine ⟨hc,x / x.gcd y,y / x.gcd y,Nat.coprime_div_gcd_div_gcd hg,?_⟩
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] using And.intro hx hy
  rintro ⟨hc,u,v,huv,hx,hy⟩
  exact ⟨⟨(u*c,v*c),mem_product.mpr ⟨hx,hy⟩,by
    simp only [Nat.gcd_mul_right, huv.gcd_eq_one, one_mul]⟩,hc⟩

/-- 非空时，全部大公因数恰好填满同一方向的整数区间。 -/
theorem sieveTail_interval (hs : shortFrequency m n k D a b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : (sieveTail m n k D).Nonempty) :
    ∃ u v : ℕ, (u,v) ∈ pairs m n k (D-1) 0 1 ∧ a * u + b * v = 0 ∧
      sieveTail m n k D = Ioc (low m n (D-1) (u,v)) (high m n k (u,v)) := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨hd,u,v,hcop,hx,hy⟩ := mem_sieveTail.mp hc
  have hD : 0 < D := by
    unfold shortFrequency at hs
    exact Int.ofNat_lt.mp (lt_of_le_of_lt (by positivity) hs)
  have hu := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1)
  have hv := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (mem_Ioc.mp hy).1)
  have he := sieve_lock_mem hs hd hx hy
  refine ⟨u,v,mem_pairs.mpr ⟨hu,hv,hcop,by simp [hu.ne'],c,by omega,hx,hy⟩,he,?_⟩
  ext z
  rw [mem_sieveTail,mem_Ioc,Alignment.Sieve.mem hu hv]
  constructor
  · rintro ⟨hz,r,s,hrs,hr,hs'⟩
    obtain ⟨rfl,rfl⟩ := sieve_lock_unique hab he (sieve_lock_mem hs hz hr hs') hcop hrs
    exact ⟨by omega,hr,hs'⟩
  · rintro ⟨hz,hr,hs'⟩
    exact ⟨by omega,u,v,hcop,hr,hs'⟩

/-- 全部例外块共用一份计数上界和同一个高度约束。只需单向整除。 -/
theorem sieveTail_height (hs : shortFrequency m n k D a b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hne : (sieveTail m n k D).Nonempty) :
    ∃ u v : ℕ, 0 < v ∧ v < u ∧ u.Coprime v ∧ a * u + b * v = 0 ∧
      m + 1 ≤ (k - 1) * 4 ^ (2*u) ∧ #(sieveTail m n k D) ≤ (k - 1)/u + 1 := by
  obtain ⟨u,v,hp,he,ht⟩ := sieveTail_interval hs hab hne
  obtain ⟨hu,hv,hcop,_⟩ := mem_pairs.mp hp
  have hlt : v < u := pair_lt hm hp
  refine ⟨u,v,hv,hlt,hcop,he,?_,?_⟩
  · have hh := Alignment.direction hk hv hlt hcop (pair_inside hp) hd
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show Alignment.rate u v ≤ 2*u by unfold Alignment.rate; split <;> omega)))
  · rw [ht,Nat.card_Ioc]
    exact cost_width (z := (u,v)) hu

/-- 无需假设尾部非空。高度下界可直接换成尾部个数上界。 -/
theorem sieveTail_card_le {R : ℕ}
    (hs : shortFrequency m n k D a b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hR : 0 < R) (hh : (k - 1) * 4 ^ (2 * ((k - 1) / R)) < m + 1) :
    #(sieveTail m n k D) ≤ R := by
  by_cases hne : (sieveTail m n k D).Nonempty
  · obtain ⟨u,v,hp,_,ht⟩ := sieveTail_interval hs hab hne
    rw [ht,Nat.card_Ioc]
    exact (cost_width (z := (u,v)) (mem_pairs.mp hp).1).trans (cost_capped hm hd hp hR hh)
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- 不涉及实数除法的例外块条件。 -/
theorem shortFrequency_of_block (ha : 4 * |a| * k ≤ (D : ℤ)) (hb : 4 * |b| * k ≤ (D : ℤ))
    (hw : 2 * |a * m + b * n| < (D : ℤ)) : shortFrequency m n k D a b := by
  unfold shortFrequency
  linarith only [ha,hb,hw]

/-- 检测核所用频率矩形内的不同点，投影后至少相隔 D/2。 -/
def sieveSeparated (m n k D : ℕ) : Prop :=
  ∀ a b r s : ℤ, 8 * |a| * k ≤ (D : ℤ) → 8 * |b| * k ≤ (D : ℤ) →
    8 * |r| * k ≤ (D : ℤ) → 8 * |s| * k ≤ (D : ℤ) → a ≠ r ∨ b ≠ s →
    (D : ℤ) ≤ 2 * |(a * m + b * n) - (r * m + s * n)|

theorem sieve_separated
    (hn : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ¬ shortFrequency m n k D a b) :
    sieveSeparated m n k D := by
  intro a b r s ha hb hr hs hne
  have aux (x y : ℤ) (hx : 8 * |x| * k ≤ (D : ℤ)) (hy : 8 * |y| * k ≤ (D : ℤ)) :
      4 * |x-y| * k ≤ (D : ℤ) := by
    have h := mul_le_mul_of_nonneg_right (abs_sub x y) (Int.natCast_nonneg k)
    linarith only [hx,hy,h]
  by_contra! hw
  apply hn (a-r) (b-s) (hne.imp sub_ne_zero.mpr sub_ne_zero.mpr)
  apply shortFrequency_of_block (aux a r ha hr) (aux b s hb hs)
  rwa [sub_mul,sub_mul,sub_add_sub_comm]

/-- 在每个起点 D，或频率分离，或从 D 开始的整个尾部已足够小。 -/
theorem sieveTail_or_separated {R : ℕ} (D : ℕ)
    (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hR : 0 < R) (hh : (k - 1) * 4 ^ (2 * ((k - 1) / R)) < m + 1) :
    #(sieveTail m n k D) ≤ R ∨ sieveSeparated m n k D := by
  by_cases hn : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ¬ shortFrequency m n k D a b
  · exact Or.inr (sieve_separated hn)
  push Not at hn
  obtain ⟨a,b,hab,hs⟩ := hn
  exact Or.inl (sieveTail_card_le hs hab hm hd hR hh)

end Erdos677.Ray
