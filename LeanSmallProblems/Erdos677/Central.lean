module

public import LeanSmallProblems.Erdos677.Gcd

/-!
# Erdős 677 奇数长度中心行的二阶余项

中心行调和差为零。保留每列带符号的一阶差及其模公因数立方的二阶项。
-/

@[expose] public section
namespace Erdos677.Central
open Erdos677.Cross Finset

private lemma cubic {L x y a b F G δ g : ℤ} (hx : g ∣ x) (hy : g ∣ y)
    (hf : ∃ u, L ^ 2 * F = L ^ 2 + x ^ 2 * u)
    (hg : ∃ v, L ^ 2 * G = L ^ 2 + y * L * δ + y ^ 2 * v)
    (he : x * a * F = y * b * G) (hd : g ^ 2 ∣ L * (y * b - x * a)) :
    g ^ 3 ∣ L ^ 2 * b * (y * b - x * a) + L * a ^ 2 * δ * x ^ 2 := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  have ht : g ^ 3 ∣ L * (y * b - x * a) * (y * b + x * a) * δ := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hd
      (dvd_add (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hx _))) _
  have eq : L ^ 2 * b * (y * b - x * a) + L * a ^ 2 * δ * x ^ 2 =
      x ^ 3 * (a * b * u) - y ^ 3 * (b ^ 2 * v) - L * (y * b - x * a) * (y * b + x * a) * δ := by
    linear_combination -L ^ 2 * b * he + x * a * b * hu - y * b ^ 2 * hv
  rw [eq]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 3) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy 3) _)) ht

/-- 同一行各列共用 b。d 是正的一阶差，h 是二阶项的系数。 -/
structure Column (L x y b g : ℤ) where
  d : ℤ
  h : ℤ
  pos : 0 < d
  small : d ≤ 2 * L ^ 2 * x
  bound : |h| ≤ L ^ 7
  residue : x ∣ d - y * b
  square : g ^ 2 ∣ L * d
  cube : g ^ 3 ∣ L ^ 2 * b * d + h * x ^ 2

theorem column {m n k i j r x y g t s : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hi : k = i + i + 1) (hj : k = j + r + 1)
    (hx : x = m + i + 1) (hy : y = n + j + 1)
    (ht : 0 < t) (dt : t ∣ Nat.lcmUpto k) (ds : s ∣ Nat.lcmUpto k)
    (he : k * (m + k).choose k * t = k * (n + k).choose k * s)
    (gx : g ∣ x) (gy : g ∣ y) :
    ∃ c : Column (Nat.lcmUpto k) x y (↑(s * (k - 1).choose i)) g,
      (j ≤ r → 0 ≤ c.h) ∧ (r ≤ j → c.h ≤ 0) := by
  let L := Nat.lcmUpto k
  let a := (-1 : ℤ) ^ i * (-1 : ℤ) ^ j * ↑(t * (k - 1).choose j)
  let b : ℤ := ↑(s * (k - 1).choose i)
  have ea : |a| = ↑(t * (k - 1).choose j) := by simp [a,abs_mul,abs_pow]
  have ba : |a| ≤ (L : ℤ) ^ 2 := by
    rw [ea,sq]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (Nat.lcmUpto_pos _) dt)
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (coeff_dvd (by omega)))
  have bb : b ≤ (L : ℤ) ^ 2 := by
    unfold b
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (Nat.lcmUpto_pos _) ds)
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (coeff_dvd (by omega)))
  have e : (x : ℤ) * a * signedRest x i i = (y : ℤ) * b * signedRest y j r := by
    have eq : x * (t * (k - 1).choose j) * rest x i i =
        y * (s * (k - 1).choose i) * rest y j r := by
      calc
        _ = x * rest x i i * t * (k - 1).choose j := by ring
        _ = k * (n + k).choose k * s * (k - 1).choose i * (k - 1).choose j := by
          rw [← at_member hi hx, ← he]; ring
        _ = _ := by rw [mul_right_comm _ ((k - 1).choose i),
                        mul_right_comm _ s, at_member hj hy]; ring
    have hh : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← mul_pow]; simp
    have ee := congrArg (Nat.cast : ℕ → ℤ) eq
    simp only [Nat.cast_mul] at ee
    unfold a b signedRest
    push_cast
    linear_combination (-1 : ℤ) ^ j * ee +
      (x : ℤ) * (-1 : ℤ) ^ j * t * (k - 1).choose j * rest x i i * hh
  have hd : (x : ℤ) * a < (y : ℤ) * b := by
    have h := congrArg abs e
    simp only [abs_mul,rest_abs, Nat.abs_cast, show |b| = b by simp [b]] at h
    have hp : 0 < (x : ℤ) * |a| := by
      rw [ea]
      have := Nat.choose_pos (show j ≤ k - 1 by omega)
      have : 0 < x := by omega
      positivity
    have hr : (rest y j r : ℤ) < rest x i i := by
      exact_mod_cast rest_lt hk hm hi hj hx hy (by omega)
    have hlt := mul_lt_mul_of_pos_left hr hp
    rw [h] at hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      (lt_of_mul_lt_mul_right hlt (by positivity))
  have hl : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos _) (upto (by omega) le_rfl)
  have dx : (g : ℤ) ∣ x := by exact_mod_cast gx
  have dy : (g : ℤ) ∣ y := by exact_mod_cast gy
  obtain ⟨f,F⟩ := expansion hi (by omega : i < x)
  obtain ⟨q,G⟩ := expansion hj (by omega : j < y)
  have hsq : (g : ℤ) ^ 2 ∣ (L : ℤ) * (y * b - x * a) := by
    rw [← neg_sub, mul_neg, dvd_neg]
    exact first_dvd dx dy f q e
  refine ⟨⟨_, (L : ℤ) * a ^ 2 * delta L j r, sub_pos.mpr hd, ?_, ?_, ?_, hsq, ?_⟩, ?_, ?_⟩
  · have h₁ := mul_le_mul (show (y : ℤ) ≤ x by omega) bb (by unfold b; positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs a |>.trans ba) (show 0 ≤ (x : ℤ) by positivity)
    linarith
  · rw [abs_mul,abs_mul,abs_pow,Nat.abs_cast]
    calc
      _ ≤ (L : ℤ) * ((L : ℤ) ^ 2) ^ 2 * (L : ℤ) ^ 2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ba 2) (by positivity))
          (delta_bound (by omega) (by omega)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_right _ _
  · simp only [delta,sub_self,mul_zero,add_zero] at F
    exact cubic dx dy F G e hsq
  · intro h
    have hh : harm L j ≤ harm L r := h.eq_or_lt.elim (by rintro rfl; exact le_rfl)
      fun h ↦ (harm_lt h (by omega)).le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hh))
  · intro h
    have hh : harm L r ≤ harm L j := h.eq_or_lt.elim (by rintro rfl; exact le_rfl)
      fun h ↦ (harm_lt h (by omega)).le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by exact_mod_cast hh))

/-- 用第二列消去第一列的二阶余项。选择列的顺序使两项同号。 -/
theorem join {L x y z b : ℤ} {u v : ℕ} (c : Column L x y b u) (e : Column L x z b v)
    (hL : 1 ≤ L) (hx : 0 < x) (hb : 0 < b) (bb : b ≤ L ^ 2)
    (hu : (u : ℤ) ∣ x) (hy : (u : ℤ) ∣ y) (hv : (v : ℤ) ∣ x)
    (hc : u.Coprime v) (hz : |z - y| ≤ L) (hh : 0 ≤ c.h * (z - y)) :
    (u : ℤ) ^ 3 * (v : ℤ) ^ 2 ≤ 5 * L ^ 10 * x ^ 2 := by
  let N := L ^ 2 * b * c.d * e.d + c.h * (z - y) * b * x ^ 2
  have h₁ : (u : ℤ) ^ 3 ∣ N := by
    have hd : (u : ℤ) ∣ e.d - (z - y) * b := by
      -- 第二列的差模 u 只留下列距乘 b。
      rw [show e.d - (z - y) * b = e.d - z * b + y * b by ring]
      exact dvd_add (hu.trans e.residue) (dvd_mul_of_dvd_left hy _)
    have eq : N = (L ^ 2 * b * c.d + c.h * x ^ 2) * e.d - x ^ 2 * (e.d - (z - y) * b) * c.h := by
      unfold N; ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_left c.cube _)
      (dvd_mul_of_dvd_left (by rw [pow_succ]; exact mul_dvd_mul (pow_dvd_pow_of_dvd hu _) hd) _)
  have h₂ : (v : ℤ) ^ 2 ∣ N := by
    unfold N
    rw [show L ^ 2 * b * c.d * e.d = L * b * c.d * (L * e.d) by ring]
    exact dvd_add (dvd_mul_of_dvd_right e.square _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv _) _)
  have hd : (u : ℤ) ^ 3 * (v : ℤ) ^ 2 ∣ N := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,Int.natCast_dvd]
    rw [← Nat.cast_pow,Int.natCast_dvd] at h₁ h₂
    exact (hc.pow 3 2).mul_dvd_of_dvd_of_dvd h₁ h₂
  have hp := c.pos
  have hq := e.pos
  have hN : 0 < N := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have ht : c.h * (z - y) ≤ L ^ 7 * L := by
    rw [← abs_of_nonneg hh,abs_mul]
    exact mul_le_mul c.bound hz (abs_nonneg _) (by positivity)
  refine (Int.le_of_dvd hN hd).trans ?_
  calc
    N ≤ L ^ 2 * L ^ 2 * (2 * L ^ 2 * x) * (2 * L ^ 2 * x) + L ^ 7 * L * L ^ 2 * x ^ 2 := by
      unfold N
      gcongr
      · exact c.small
      · exact e.small
    _ = 4 * L ^ 8 * x ^ 2 + L ^ 10 * x ^ 2 := by ring
    _ ≤ 4 * L ^ 10 * x ^ 2 + L ^ 10 * x ^ 2 := by gcongr; norm_num
    _ = _ := by ring

private lemma combine {L x u v : ℕ}
    (h : (u : ℤ) ^ 3 * (v : ℤ) ^ 2 ≤ 5 * (L : ℤ) ^ 10 * (x : ℤ) ^ 2)
    (hv : v ^ 2 ≤ 2 * L ^ 3 * x) : (u * v) ^ 6 ≤ 50 * L ^ 23 * x ^ 5 := by
  have hu : u ^ 3 * v ^ 2 ≤ 5 * L ^ 10 * x ^ 2 := by exact_mod_cast h
  calc
    _ = (u ^ 3 * v ^ 2) ^ 2 * v ^ 2 := by ring
    _ ≤ (5 * L ^ 10 * x ^ 2) ^ 2 * (2 * L ^ 3 * x) := Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hv
    _ = _ := by ring

/-- 任意两列（允许相同）所容纳的两个互素因子的联合上界。 -/
theorem pair {m n k i x y z u v : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k)
    (hy : y ∈ Ioc n (n + k)) (hz : z ∈ Ioc n (n + k))
    (ux : u ∣ x) (uy : u ∣ y) (vx : v ∣ x) (vz : v ∣ z) (hc : u.Coprime v) :
    (u * v) ^ 6 ≤ 50 * (Nat.lcmUpto k) ^ 23 * x ^ 5 := by
  let L := Nat.lcmUpto k
  have hL : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos _) (upto (by omega) le_rfl)
  have hL' : 1 ≤ (L : ℤ) := by omega
  have hx' : 0 < (x : ℤ) := by omega
  have hxk : x ∈ Ioc m (m + k) := mem_Ioc.mpr (by omega)
  obtain ⟨t,ht,dt,et⟩ := scale (by omega : 0 < k) m
  obtain ⟨s,hs,ds,es⟩ := scale (by omega : 0 < k) n
  rw [et,es] at he
  let b : ℤ := ↑(s * (k - 1).choose i)
  have hb : 0 < b := by
    have := Nat.choose_pos (show i ≤ k - 1 by omega)
    unfold b
    positivity
  have bb : b ≤ (L : ℤ) ^ 2 := by
    unfold b
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (Nat.lcmUpto_pos _) ds)
      (Nat.le_of_dvd (Nat.lcmUpto_pos _) (coeff_dvd (by omega)))
  have obtainCol (w g : ℕ) (hw : w ∈ Ioc n (n + k)) (hg : g ∣ x) (hd : g ∣ w) :
      ∃ c : Column L x w b g, (w ≤ n + i + 1 → 0 ≤ c.h) ∧ (n + i + 1 ≤ w → c.h ≤ 0) := by
    have := mem_Ioc.mp hw
    obtain ⟨c,h₁,h₂⟩ := column (j := w - n - 1) (r := n + k - w) hk hm hi (by omega)
      hx (by omega : w = n + (w - n - 1) + 1) ht dt ds he hg hd
    exact ⟨c,fun _ ↦ h₁ (by omega),fun _ ↦ h₂ (by omega)⟩
  obtain ⟨c,cp,cn⟩ := obtainCol y u hy ux uy
  obtain ⟨e,ep,en⟩ := obtainCol z v hz vx vz
  have hu : (u : ℤ) ∣ x := by exact_mod_cast ux
  have hv : (v : ℤ) ∣ x := by exact_mod_cast vx
  have hy' := mem_Ioc.mp hy
  have hz' := mem_Ioc.mp hz
  rw [← et,← es] at he
  have h₁ (hh : 0 ≤ c.h * ((z : ℤ) - y)) : (u * v) ^ 6 ≤ 50 * L ^ 23 * x ^ 5 := by
    apply combine (join c e hL' hx' hb bb hu (by exact_mod_cast uy) hv hc
      (abs_le.mpr (by omega)) hh)
    refine (cross_square hk hm he hxk hz vx vz).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ (hh : 0 ≤ e.h * ((y : ℤ) - z)) : (u * v) ^ 6 ≤ 50 * L ^ 23 * x ^ 5 := by
    rw [mul_comm u v]
    apply combine (join e c hL' hx' hb bb hv (by exact_mod_cast vz) hu hc.symm
      (abs_le.mpr (by omega)) hh)
    refine (cross_square hk hm he hxk hy ux uy).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rcases le_total y z with h | h
  · rcases le_total y (n + i + 1) with h' | h'
    · exact h₁ (mul_nonneg (cp h') (by omega))
    · exact h₂ (mul_nonneg_of_nonpos_of_nonpos (en (by omega)) (by omega))
  · rcases le_total z (n + i + 1) with h' | h'
    · exact h₂ (mul_nonneg (ep h') (by omega))
    · exact h₁ (mul_nonneg_of_nonpos_of_nonpos (cn (by omega)) (by omega))

/-- 从中心数本身读出限制，无需事先知道两列的位置。 -/
theorem powers {m n k i x p q a b : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hu : p ^ a ∣ x) (hv : q ^ b ∣ x) :
    (p ^ a * q ^ b) ^ 6 ≤ 50 * (Nat.lcmUpto k) ^ 23 * x ^ 5 := by
  have hd : x ∣ lcmInterval n k := by
    rw [← he]
    exact dvd_lcmInterval (by omega) (by omega)
  have col {r e : ℕ} (hr : r.Prime) (hrx : r ^ e ∣ x) :
      ∃ y ∈ Ioc n (n + k), r ^ e ∣ y := by
    by_cases h : e = 0
    · exact ⟨n + 1,mem_Ioc.mpr (by omega),by simp [h]⟩
    exact exists_pow_dvd_of_pow_dvd_lcmInterval hr (Nat.pos_of_ne_zero h) (hrx.trans hd)
  obtain ⟨y,hy,uy⟩ := col hp hu
  obtain ⟨z,hz,vz⟩ := col hq hv
  exact pair hk hm hi hx he hy hz hu uy hv vz (Nat.coprime_pow_primes _ _ hp hq hne)

/-- 中心数至多有两种素因子时的显式高度上界。 -/
theorem sparse {m n k i x : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hi : k = i + i + 1) (hx : x = m + i + 1)
    (he : lcmInterval m k = lcmInterval n k) (hs : x.primeFactors.card ≤ 2) :
    x ≤ 50 * (Nat.lcmUpto k) ^ 23 := by
  have hxp : 0 < x := by omega
  have hf := Nat.prod_primeFactors_pow_factorization hxp.ne'
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hxp 5)
  rw [← pow_succ']
  rcases show x.primeFactors.card = 0 ∨ x.primeFactors.card = 1 ∨ x.primeFactors.card = 2
    from by omega with h | h | h
  · rw [card_eq_zero.mp h,prod_empty] at hf
    omega
  · obtain ⟨p,ep⟩ := card_eq_one.mp h
    have hp := Nat.prime_of_mem_primeFactors (show p ∈ x.primeFactors by simp [ep])
    rw [ep,prod_singleton] at hf
    obtain ⟨q,hq,hne⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q := by
      by_cases e : p = 2
      · exact ⟨3,Nat.prime_three,by omega⟩
      · exact ⟨2,Nat.prime_two,e⟩
    have hh := powers (a := x.factorization p) (b := 0) hk hm hi hx he hp hq hne
      (dvd_of_eq hf.symm) (by simp)
    rw [pow_zero,mul_one,← hf] at hh
    exact hh
  · obtain ⟨p,q,hne,ep⟩ := card_eq_two.mp h
    have hp := Nat.prime_of_mem_primeFactors (show p ∈ x.primeFactors by simp [ep])
    have hq := Nat.prime_of_mem_primeFactors (show q ∈ x.primeFactors by simp [ep])
    rw [ep,prod_pair hne] at hf
    have hh := powers (a := x.factorization p) (b := x.factorization q) hk hm hi hx he hp hq hne
      ((dvd_mul_right _ _).trans (dvd_of_eq hf.symm))
      ((dvd_mul_left _ _).trans (dvd_of_eq hf.symm))
    rw [← hf] at hh
    exact hh

end Erdos677.Central
