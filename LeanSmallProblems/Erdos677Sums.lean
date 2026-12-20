module

public import LeanSmallProblems.Erdos677

/-!
# Erdős 677 的六个余弦和判据

略大于 2k 的素数 p 是否整除区间最小公倍数，几乎由 sin(2πn/p) 的符号决定。
用两个正弦乘积的二次多项式检测符号分歧，展开后只需六个一维频率。
外部指数和估计及渐近推论见 notes/erdos677-sums.md。
-/

@[expose] public section

namespace Erdos677.Sums

open Finset Real

/-- 以 p 为模的相位。 -/
noncomputable def phase (n p : ℕ) : ℝ := 2 * π * n / p

/-- 观测窗口。 -/
def window (k : ℕ) : Finset ℕ :=
  (Ioc (2 * k) (101 * k / 50)).filter Nat.Prime

theorem hit_iff {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    p ∣ lcmInterval n k ↔ p ≤ n % p + k := by
  have hmod := Nat.mod_add_div n p
  have hlt := Nat.mod_lt n hp.pos
  constructor
  · intro h
    obtain ⟨x, hx, a, ha⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp one_pos
      (show p ^ 1 ∣ lcmInterval n k by simpa using h)
    rw [pow_one] at ha
    simp only [mem_Ioc] at hx
    have hl : n / p < a := by
      by_contra! hle
      have := Nat.mul_le_mul_left p hle
      omega
    have := Nat.mul_le_mul_left p (show n / p + 1 ≤ a from hl)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · intro h
    exact (dvd_mul_right p (n / p + 1)).trans
      (dvd_lcmInterval (by rw [Nat.mul_add, Nat.mul_one]; omega)
        (by rw [Nat.mul_add, Nat.mul_one]; omega))

private lemma period {p : ℕ} (hp : 0 < p) (n : ℕ) :
    sin (phase n p) = sin (phase (n % p) p) := by
  have he : phase n p = phase (n % p) p + (n / p : ℕ) * (2 * π) := by
    have hn : (n : ℝ) = ↑(n % p) + (p : ℝ) * ↑(n / p) := by
      exact_mod_cast (Nat.mod_add_div n p).symm
    unfold phase
    rw [hn]
    field_simp
  rw [he, sin_add_nat_mul_two_pi]

private lemma signs {p k : ℕ} (hpw : p ∈ window k) (n : ℕ) :
    (p ∣ lcmInterval n k → sin (phase n p) ≤ 0) ∧
    (¬p ∣ lcmInterval n k → -(1 / 25 : ℝ) ≤ sin (phase n p)) := by
  obtain ⟨h, hp⟩ := mem_filter.mp hpw
  obtain ⟨hl, hu⟩ := mem_Ioc.mp h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : (↑(n % p) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hp.pos
  rw [period hp.pos, hit_iff hp]
  constructor
  · intro hit
    have h₁ : (p : ℝ) ≤ 2 * ↑(n % p) := by exact_mod_cast (show p ≤ 2 * (n % p) by omega)
    have h₂ : π ≤ phase (n % p) p := by
      rw [phase, le_div_iff₀ hp']
      nlinarith [pi_pos]
    have h₃ : phase (n % p) p ≤ 2 * π := by
      rw [phase, div_le_iff₀ hp']
      nlinarith [pi_pos]
    have ht := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h₃) (by linarith)
    rw [sin_two_pi_sub] at ht
    exact neg_nonneg.mp ht
  · intro miss
    have h₁ : (200 : ℝ) * ↑(n % p) ≤ 101 * p := by
      exact_mod_cast (show 200 * (n % p) ≤ 101 * p by omega)
    have h₂ : phase (n % p) p ≤ π + 1 / 25 := by
      rw [phase, div_le_iff₀ hp']
      nlinarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le,
        mul_le_mul_of_nonneg_right pi_le_four hp'.le]
    by_cases hπ : phase (n % p) p ≤ π
    · exact le_trans (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
        (by unfold phase; positivity) hπ)
    have ht := sin_le (sub_nonneg.mpr (le_of_not_ge hπ))
    rw [sin_sub_pi] at ht
    linarith

private lemma lower_mul {a b : ℝ} (ha : -(1 / 25 : ℝ) ≤ a)
    (hb : -(1 / 25 : ℝ) ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    -(1 / 25 : ℝ) ≤ a * b := by
  rcases le_total 0 a with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hb h]
  · nlinarith [mul_le_mul_of_nonpos_left hb' h]

/-- 素数 p 恰好只整除一边。 -/
def splitAt (m n k p : ℕ) : Prop :=
  ¬ (p ∣ lcmInterval m k ↔ p ∣ lcmInterval n k)

instance (m n k p : ℕ) : Decidable (splitAt m n k p) := by
  unfold splitAt
  infer_instance

private lemma detector {m n k p : ℕ} (hp : p ∈ window k) :
    let z := sin (phase m p) * sin (phase n p)
    8 * (z ^ 2 - z) ≤ 1 + 16 * (if splitAt m n k p then (1 : ℝ) else 0) := by
  intro z
  have hz : |z| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_sin_le_one (phase m p)) (abs_sin_le_one (phase n p))
      (abs_nonneg _) zero_le_one
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  split
  · nlinarith
  · rename_i h
    have he := not_not.mp (show ¬¬ (_ ↔ _) from h)
    have hz' : -(1 / 25 : ℝ) ≤ z := by
      by_cases hd : p ∣ lcmInterval m k
      · exact le_trans (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
          ((signs hp m).1 hd) ((signs hp n).1 (he.mp hd)))
      exact lower_mul ((signs hp m).2 hd) ((signs hp n).2 (mt he.mpr hd))
        (sin_le_one _) (sin_le_one _)
    nlinarith

private lemma expand (x y : ℝ) :
    8 * ((sin x * sin y) ^ 2 - sin x * sin y) =
      2 - 2 * cos (2 * x) - 2 * cos (2 * y) +
      cos (2 * (x - y)) + cos (2 * (x + y)) - 4 * cos (x - y) + 4 * cos (x + y) := by
  rw [mul_sub 2 x y, mul_add 2 x y, cos_sub, cos_add, cos_sub, cos_add,
    cos_two_mul_eq_one_sub, cos_two_mul_eq_one_sub]
  ring

/-- 一维余弦和，分母只取窗口内的素数。 -/
noncomputable def C (k t : ℕ) : ℝ := ∑ p ∈ window k, cos (phase t p)

/-- 分开两个区间的素数集合。 -/
def witnesses (m n k : ℕ) := (window k).filter (splitAt m n k)

theorem six_sums {m n : ℕ} (hm : n ≤ m) (k : ℕ) :
    (#(window k) : ℝ) ≤
      2 * C k (2 * m) + 2 * C k (2 * n) - C k (2 * (m - n)) - C k (2 * (m + n)) +
      4 * C k (m - n) - 4 * C k (m + n) + 16 * #(witnesses m n k) := by
  have h := sum_le_sum (s := window k) (fun p hp ↦ detector (m := m) (n := n) hp)
  have hd (p : ℕ) : phase (m - n) p = phase m p - phase n p := by
    rw [phase, Nat.cast_sub hm, phase, phase]; ring
  have hs (p : ℕ) : phase (m + n) p = phase m p + phase n p := by
    unfold phase; push_cast; ring
  have ht (a p : ℕ) : phase (2 * a) p = 2 * phase a p := by
    unfold phase; push_cast; ring
  simp only [expand, ← hd, ← hs, ← ht, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  unfold C witnesses
  linarith

/-- 六个频率，可以有重复。 -/
def freqs (m n : ℕ) : Finset ℕ :=
  {2 * m, 2 * n, 2 * (m - n), 2 * (m + n), m - n, m + n}

/-- 即使不假设区间不交，只要六个和都够小，就有正比例的素数分开两段。 -/
theorem many_witnesses {m n k : ℕ} (hm : n ≤ m)
    (h : ∀ t ∈ freqs m n, 28 * |C k t| ≤ #(window k)) :
    #(window k) ≤ 32 * #(witnesses m n k) := by
  have hlo (t) (ht : t ∈ freqs m n) := (neg_le_abs (C k t))
  have hb (t) (ht : t ∈ freqs m n) :
      -(#(window k) : ℝ) ≤ 28 * C k t ∧ 28 * C k t ≤ #(window k) := by
    constructor <;> linarith [h t ht, hlo t ht, le_abs_self (C k t)]
  have he : (#(window k) : ℝ) ≤ 32 * #(witnesses m n k) := by
    linarith only [six_sums hm k, (hb (2*m) (by simp [freqs])).2,
      (hb (2*n) (by simp [freqs])).2, (hb (2*(m-n)) (by simp [freqs])).1,
      (hb (2*(m+n)) (by simp [freqs])).1, (hb (m-n) (by simp [freqs])).2,
      (hb (m+n) (by simp [freqs])).1]
  exact_mod_cast he

theorem ne_of_small_sums {m n k : ℕ} (hm : n ≤ m) (hw : (window k).Nonempty)
    (h : ∀ t ∈ freqs m n, 28 * |C k t| ≤ #(window k)) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro eq
  have he : witnesses m n k = ∅ := by ext; simp [witnesses, splitAt, eq]
  have hl := many_witnesses hm h
  rw [he, card_empty, mul_zero] at hl
  exact (card_pos.mpr hw).not_ge hl

/-! ### 把两项外部估计的量词接回原问题 -/

open scoped Nat

/-- 小起点或小间距都迫使右端起点小。这里刻意保留粗界，方便更换指数和估计。 -/
theorem two_bounds {m n k u : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k ∣ lcmInterval n k) (hu : min n (m - n) ≤ u) :
    m < k * (u + k)^2 ∧ (∀ b : ℕ, u ≤ b*k → m < k * 4^(b+1)) := by
  have hf := (Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)
  have bound (a r : ℕ) (hd : lcmInterval m k ∣ lcmInterval a r) :
      (m+1)^k ≤ (k-1)! * lcmInterval a r := by
    have h := prod_le_of_lcmInterval_eq (m := m) hk rfl
    rw [prod_Ioc_eq_prodI] at h
    exact (pow_le_prodI m k).trans (h.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmInterval_pos _ _) hd)))
  obtain ⟨a, r, har, hr, hra⟩ : ∃ a r, a + r ≤ u + k ∧ r ≤ 2*k ∧
      (m+1)^k ≤ (k-1)! * lcmInterval a r := by
    rcases min_le_iff.mp hu with hn | hd
    · exact ⟨n, k, by omega, by omega, bound _ _ he⟩
    · exact ⟨m-n-k, 2*k-1, by omega, by omega,
        bound _ _ (lcmInterval_dvd_lcmInterval_diff_of_dvd hk hm he)⟩
  have aux (v : ℕ) (hv : lcmInterval a r ≤ v^k) : m < k * v := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [mul_pow]
    exact hra.trans (Nat.mul_le_mul hf hv)
  constructor
  · apply aux
    have h := Nat.le_of_dvd (prod_Ioc_pos a r) (lcmInterval_dvd_prod a r)
    rw [prod_Ioc_eq_prodI] at h
    rw [← pow_mul]
    exact h.trans ((prodI_le_pow a r).trans ((Nat.pow_le_pow_left har r).trans
      (Nat.pow_le_pow_right (by omega) hr)))
  · intro b hb
    apply aux
    have hd : lcmInterval a r ∣ lcmInterval 0 (a+r) := by
      apply Finset.lcm_dvd
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
      exact dvd_lcmInterval (i := x) (by omega) (by omega)
    rw [lcmInterval_zero_eq_lcmUpto] at hd
    rw [← pow_mul]
    exact (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd).trans
      ((lcmUpto_le_four_pow _).trans (Nat.pow_le_pow_right (by decide)
        (by rw [Nat.add_mul, one_mul]; omega)))

/-- 左右两种结论共用的参数范围。 -/
private theorem locate {k b u m n : ℕ} (hk : 0 < k)
    (hp : ∀ a : ℕ, k ≤ a → a < k * 4^(b+1) → ∃ p ∈ Ioc a (a+k), Nat.Prime p)
    (hm : n + k ≤ m) (hu : min n (m - n) ≤ u) (he : lcmInterval m k ∣ lcmInterval n k) :
    b*k < min n (m-n) ∧ 4*m ≤ 4*k*(u+k)^2 := by
  constructor
  · by_contra! h
    obtain ⟨p,hp₁,hp₂⟩ := hp m (by omega) ((two_bounds hk hm he h).2 b le_rfl)
    exact lcmInterval_not_dvd_of_isPrimePow hp₂.isPrimePow hp₁
      (hm.trans_lt (mem_Ioc.mp hp₁).1) he
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (two_bounds hk hm he hu).1.le

/-- 有限尺度的接口。第一项只需在固定倍数范围有素数，第二项只需一维的一致估计。 -/
theorem exclude {k b u : ℕ} (hk : 0 < k) (hw : (window k).Nonempty)
    (hp : ∀ a : ℕ, k ≤ a → a < k * 4^(b+1) → ∃ p ∈ Ioc a (a+k), Nat.Prime p)
    (hc : ∀ t : ℕ, b*k ≤ t → t ≤ 4*k*(u+k)^2 → 28 * |C k t| ≤ #(window k))
    {m n : ℕ} (hm : n + k ≤ m) (hu : min n (m - n) ≤ u) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  obtain ⟨hl, hr⟩ := locate hk hp hm hu he.dvd
  refine ne_of_small_sums (by omega : n ≤ m) hw ?_ he
  intro t ht
  simp only [freqs, mem_insert, mem_singleton] at ht
  exact hc t (by omega) (by omega)

/-- 窗口中整除该区间最小公倍数的素数。 -/
def hits (a k : ℕ) := (window k).filter fun p ↦ p ∣ lcmInterval a k

/-- 两边命中数近似平衡时，至少 1/128 的素数只整除右边。 -/
theorem many_right {m n k : ℕ} (hm : n ≤ m)
    (h : ∀ t ∈ freqs m n, 28 * |C k t| ≤ #(window k))
    (hb : 64 * #(hits n k) ≤ 64 * #(hits m k) + #(window k)) :
    #(window k) ≤ 128 * #(hits m k \ hits n k) := by
  have hs : witnesses m n k ⊆ (hits m k \ hits n k) ∪ (hits n k \ hits m k) := by
    intro p
    simp only [witnesses, hits, splitAt, mem_filter, mem_union, mem_sdiff]
    tauto
  have hw := (card_le_card hs).trans (card_union_le _ _)
  have hc := card_sdiff_add_card (hits m k) (hits n k)
  rw [union_comm, ← card_sdiff_add_card] at hc
  have := many_witnesses hm h
  omega

/-- 右段可任意加长。多用一条单段计数估计，就能排除单向整除。 -/
theorem exclude_dvd {k b u : ℕ} (hk : 0 < k) (hw : (window k).Nonempty)
    (hp : ∀ a : ℕ, k ≤ a → a < k * 4^(b+1) → ∃ p ∈ Ioc a (a+k), Nat.Prime p)
    (hc : ∀ t : ℕ, b*k ≤ t → t ≤ 4*k*(u+k)^2 → 28 * |C k t| ≤ #(window k))
    (hb : ∀ a : ℕ, b*k ≤ a → a ≤ k*(u+k)^2 →
      63 * #(window k) ≤ 128 * #(hits a k) ∧ 128 * #(hits a k) ≤ 65 * #(window k))
    {m n l : ℕ} (hm : n + k ≤ m) (hu : min n (m - n) ≤ u) (hl : k ≤ l) :
    ¬ lcmInterval m l ∣ lcmInterval n k := by
  intro he
  have hd : lcmInterval m k ∣ lcmInterval n k := by
    refine dvd_trans ?_ he
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp hx
    exact dvd_lcmInterval (i := x) hx₁ (by omega)
  obtain ⟨hlo, hhi⟩ := locate hk hp hm hu hd
  have hs : ∀ t ∈ freqs m n, 28 * |C k t| ≤ #(window k) := by
    intro t ht
    simp only [freqs, mem_insert, mem_singleton] at ht
    exact hc t (by omega) (by omega)
  rw [mul_assoc] at hhi
  have hh := many_right (by omega : n ≤ m) hs (by
    have h₁ := (hb n (by omega) (by omega)).2
    have h₂ := (hb m (by omega) (by omega)).1
    omega)
  have hsub : hits m k ⊆ hits n k := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp₁, hp₂.trans hd⟩
  rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, mul_zero] at hh
  exact (card_pos.mpr hw).not_ge hh

end Erdos677.Sums
