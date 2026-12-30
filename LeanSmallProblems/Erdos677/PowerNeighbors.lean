module

public import Mathlib

/-!
# 由圆分多项式产生相邻的可用比例

每个圆分因子的值只需小于素数长度。底数与指数相同时，约化后
落在相同素数上的两份圆分因子必有同一个下标。
-/

@[expose] public section
namespace Erdos677.PowerNeighbors

open Finset Polynomial

variable {n k : ℕ}

/-- 严格小于素数长度的正整数占用不了最上一层的素数。 -/
theorem small_dvd (hk : k.Prime) {a : ℕ} (ha : 0 < a) (hlt : a < k) :
    a ∣ Nat.lcmUpto k / k := by
  have hk' : k ∣ Nat.lcmUpto k := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hk.pos, le_rfl⟩)
  have ha' : a ∣ Nat.lcmUpto k := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha, hlt.le⟩)
  apply (Nat.dvd_div_iff_mul_dvd hk').mpr
  exact (hk.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (Nat.le_of_dvd ha h)).mul_dvd_of_dvd_of_dvd
    hk' ha'

/-- 底数无平方因子时，逐素数控制 n 次方。 -/
theorem power_dvd (hk : k.Prime) (hs : Squarefree n)
    (hp : ∀ p ∈ n.primeFactors, p ^ n < k) : n ^ n ∣ Nat.lcmUpto k / k := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n = n ^ n := by
    rw [prod_pow, Nat.prod_primeFactors_of_squarefree hs]
  rw [← hprod]
  apply prod_dvd_of_isRelPrime
  · exact fun p ha q hb hne => Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hne).pow _ _)
  · exact fun p ha => small_dvd hk (pow_pos (Nat.prime_of_mem_primeFactors ha).pos n) (hp p ha)

/-- 取值在整数中进行，最后用自然数绝对值。 -/
noncomputable def piece (n d : ℕ) : ℕ := ((cyclotomic d ℤ).eval (n : ℤ)).natAbs

theorem piece_prod (hn : 1 < n) :
    ∏ d ∈ n.divisors, piece n d = n ^ n - 1 := by
  have hn0 : 0 < n := by omega
  have h1 : 1 ≤ n ^ n := pow_pos hn0 _
  unfold piece
  rw [← Int.natAbs_prod, ← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn0, eval_sub, eval_pow,
    eval_X, eval_one, ← Nat.cast_pow, ← Nat.cast_one (R := ℤ), ← Nat.cast_sub h1,
    Int.natAbs_natCast]

/-- 同一素因子决定唯一的乘法阶。 -/
theorem piece_order {p d : ℕ} (hp : p.Prime) (hd : d ∣ n) (h : p ∣ piece n d) :
    d = orderOf (n : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hroot : IsRoot (cyclotomic d (ZMod p)) (Nat.castRingHom (ZMod p) n) := by
    have cast : ((n : ℤ) : ZMod p) = Int.castRingHom (ZMod p) (n : ℤ) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int d (ZMod p), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, cast, eval₂_hom, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    unfold piece at h
    exact mod_cast h
  have hpn : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic hroot).symm
  let : NeZero (d : ZMod p) := NeZero.of_not_dvd (ZMod p) fun hpd => hpn (hpd.trans hd)
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf

theorem piece_coprime {d e : ℕ} (hd : d ∣ n) (he : e ∣ n) (hne : d ≠ e) :
    (piece n d).Coprime (piece n e) :=
  Nat.coprime_of_dvd fun _ hp h1 h2 =>
    hne ((piece_order hp hd h1).trans (piece_order hp he h2).symm)

theorem piece_bounds (hn : 1 < n) {d : ℕ} (hd : d ∣ n) :
    0 < piece n d ∧ piece n d ≤ (n + 1) ^ n.totient := by
  have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hpos := cyclotomic_pos' d hn'
  have hc := cyclotomic.eval_apply (n : ℤ) d (algebraMap ℤ ℝ)
  have he : (piece n d : ℝ) = (cyclotomic d ℝ).eval (n : ℝ) := by
    unfold piece
    rw [Nat.cast_natAbs]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast] at hc
    rw [Int.cast_abs, ← hc, abs_of_pos hpos]
  have htot : d.totient ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hd)
  constructor
  · rw [← @Nat.cast_pos ℝ, he]
    exact hpos
  · apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+1) htot)
    rw [← @Nat.cast_le ℝ, he, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact cyclotomic_eval_le_add_one_pow_totient hn' d

theorem predecessor_dvd (hk : k.Prime) (hn : 1 < n)
    (ht : (n + 1) ^ n.totient < k) : n ^ n - 1 ∣ Nat.lcmUpto k / k := by
  rw [← piece_prod hn]
  apply prod_dvd_of_isRelPrime
  · exact fun _ ha _ hb hne => Nat.coprime_iff_isRelPrime.mp
      (piece_coprime (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb) hne)
  · intro d hd
    obtain ⟨hpos, hle⟩ := piece_bounds hn (Nat.dvd_of_mem_divisors hd)
    exact small_dvd hk hpos (hle.trans_lt ht)

/-- 两个相邻整数共同整除去掉长度自身的最小公倍数。 -/
theorem neighbors (hk : k.Prime) (hn : 2 ≤ n) (hs : Squarefree n)
    (hp : ∀ p ∈ n.primeFactors, p ^ n < k) (ht : (n + 1) ^ n.totient < k) :
    (n ^ n - 1) * (n ^ n - 1 + 1) ∣ Nat.lcmUpto k / k := by
  have h1 : 1 ≤ n ^ n := pow_pos (by omega : 0 < n) n
  rw [Nat.sub_add_cancel h1]
  exact ((Nat.coprime_self_sub_left h1).mpr (Nat.coprime_one_left _)).mul_dvd_of_dvd_of_dvd
    (predecessor_dvd hk hn ht) (power_dvd hk hs hp)

end Erdos677.PowerNeighbors
