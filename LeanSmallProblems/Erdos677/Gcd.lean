module

public import LeanSmallProblems.Erdos677

/-!
# Erdős 677：跨区间公因数的统一平方界

任取左右两段各一项。不指定最高素数幂的归属，也不要求公因数与 k! 互素。
归一化乘积在选中项处展开两阶。首项抵消迫使右段选中项更靠近端点，
此时调和和的绝对值严格增大，下一项不能抵消。见 notes/erdos677-gcd.md。
-/

@[expose] public section

namespace Erdos677.Cross

open Finset
open scoped Nat

/-- 删去 x 后，左边有 l 项、右边有 r 项，各自的乘积除以相应阶乘。 -/
def rest (x l r : ℕ) := (x - 1).choose l * (x + r).choose r

private def base (n k : ℕ) := k * (n + k).choose k

private lemma split_prod (m l r : ℕ) :
    prodI m (l + r + 1) = (m + l + 1) * (prodI m l * prodI (m + l + 1) r) := by
  induction r with
  | zero => simp [prodI]
  | succ r ih =>
    rw [show l + r.succ + 1 = (l + r + 1) + 1 by omega, prodI, ih, prodI]
    ring

private lemma base_prod {k : ℕ} (hk : 0 < k) (m : ℕ) :
    prodI m k = (k - 1)! * base m k := by
  rw [prodI_eq_factorial_mul_choose, show k ! = k * (k - 1)! by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1)]
  unfold base
  ring

private lemma rest_prod {m l r x : ℕ} (hx : x = m + l + 1) :
    prodI m l * prodI x r = l ! * r ! * rest x l r := by
  rw [prodI_eq_factorial_mul_choose, prodI_eq_factorial_mul_choose, rest,
    show x - 1 = m + l by omega]
  ring

theorem at_member {m k l r x : ℕ} (hk : k = l + r + 1) (hx : x = m + l + 1) :
    k * (m + k).choose k * (k - 1).choose l = x * rest x l r := by
  have hc : (k - 1).choose l * l ! * r ! = (k - 1)! := by
    simpa only [show k - 1 - l = r by omega] using
      (Nat.choose_mul_factorial_mul_factorial (show l ≤ k - 1 by omega))
  have h : prodI m k = x * (l ! * r ! * rest x l r) := by
    rw [← rest_prod hx, hk, split_prod, ← hx]
  rw [base_prod (by omega) m, ← hc] at h
  unfold base at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos l) (Nat.factorial_pos r))
  linear_combination h

lemma coeff_dvd {k l : ℕ} (hl : l ≤ k - 1) :
    (k - 1).choose l ∣ Nat.lcmUpto k := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hl).ne' (Nat.lcmUpto_ne_zero k)]
  intro p hp
  rw [Nat.factorization_lcmUpto k hp]
  exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right (Nat.sub_le _ _))

theorem scale {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ∣ Nat.lcmUpto k ∧ lcmInterval m k = k * (m + k).choose k * t := by
  have h := prod_dvd_factorial_mul_lcmInterval' hk m
  rw [prod_Ioc_eq_prodI, base_prod hk] at h
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _) h
  have hd : lcmInterval m k ∣ base m k * Nat.lcmUpto k := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    have he := at_member (m := m) (l := x - m - 1) (r := m + k - x) (k := k)
      (x := x) (by omega) (by omega)
    exact dvd_trans (dvd_of_mul_right_eq _ he.symm)
      (Nat.mul_dvd_mul_left _ (coeff_dvd (by omega)))
  have hb : 0 < base m k := Nat.mul_pos hk (Nat.choose_pos (by omega))
  rw [ht] at hd
  refine ⟨t, ?_, Nat.dvd_of_mul_dvd_mul_left hb hd, ht⟩
  exact Nat.pos_of_ne_zero fun e ↦ (lcmInterval_pos m k).ne' (by rw [ht, e, mul_zero])

/-- 以 L 为公分母的部分调和和。 -/
def harm (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => harm L i + L / (i + 1)

private lemma expand_side {L s : ℕ} (hd : ∀ i, 0 < i → i ≤ s → i ∣ L)
    (z : ℤ) (f : ℕ → ℤ) (h₀ : f 0 = 1)
    (hs : ∀ i, i < s → ((i : ℤ) + 1) * (f (i + 1) - f i) = z * f i) :
    (∃ u : ℤ, L * f s = L + z * u) ∧
    (∃ v : ℤ, (L : ℤ) ^ 2 * f s = (L : ℤ) ^ 2 + z * L * harm L s + z ^ 2 * v) := by
  induction s with
  | zero => exact ⟨⟨0, by simp [h₀]⟩, ⟨0, by simp [h₀, harm]⟩⟩
  | succ s ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih (fun i hi h ↦ hd i hi (by omega))
      (fun i hi ↦ hs i (by omega))
    let q : ℤ := ↑(L / (s + 1))
    have hq : q * ((s : ℤ) + 1) = L := by
      unfold q
      exact_mod_cast Nat.div_mul_cancel (hd (s + 1) (by omega) le_rfl)
    have he : (L : ℤ) * (f (s + 1) - f s) = q * z * f s := by
      rw [← hq, mul_assoc, hs s (by omega), mul_assoc]
    refine ⟨⟨u + q * f s, ?_⟩, ⟨v + q * u, ?_⟩⟩
    · linear_combination he + hu
    · rw [harm, Nat.cast_add]
      change _ = _ + _ * (_ + q) + _
      linear_combination (L : ℤ) * he + hv + q * z * hu

def signedRest (x l r : ℕ) : ℤ := (-1) ^ l * rest x l r

def delta (L l r : ℕ) : ℤ := (harm L r : ℤ) - harm L l

lemma upto {i k : ℕ} (hi : 0 < i) (hk : i ≤ k) : i ∣ Nat.lcmUpto k := by
  rw [← lcmInterval_zero_eq_lcmUpto]
  exact dvd_lcmInterval hi (by omega)

theorem expansion {k x l r : ℕ} (hk : k = l + r + 1) (hx : l < x) :
    let L : ℤ := ↑(Nat.lcmUpto k)
    (∃ u : ℤ, L * signedRest x l r = L + x * u) ∧
    (∃ v : ℤ, L ^ 2 * signedRest x l r =
      L ^ 2 + x * L * delta (Nat.lcmUpto k) l r + (x : ℤ) ^ 2 * v) := by
  let L := Nat.lcmUpto k
  let f (i : ℕ) : ℤ := (-1) ^ i * (x - 1).choose i
  let g (i : ℕ) : ℤ := (x + i).choose i
  have hf (i) (hi : i < l) : ((i : ℤ) + 1) * (f (i + 1) - f i) = -(x : ℤ) * f i := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (x - 1) i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    push_cast at h
    unfold f
    rw [pow_succ]
    linear_combination - ((-1 : ℤ) ^ i) * h
  have hg (i) (_ : i < r) : ((i : ℤ) + 1) * (g (i + 1) - g i) = (x : ℤ) * g i := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (x + i) i)
    push_cast at h
    unfold g
    rw [← Nat.add_assoc]
    linear_combination - h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := expand_side (L := L) (fun i hi h ↦ upto hi (by omega))
    _ _ (by simp [f]) hf
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := expand_side (L := L) (fun i hi h ↦ upto hi (by omega))
    _ _ (by simp [g]) hg
  have he : signedRest x l r = f l * g r := by
    simp [signedRest, rest, f, g, mul_assoc]
  rw [he]
  refine ⟨⟨a - u * g r, ?_⟩, ⟨v + b - u * a, ?_⟩⟩
  · linear_combination g r * hu + ha
  · unfold delta
    linear_combination hv + hb + ((L : ℤ) * g r - L) * hu - (x : ℤ) * u * ha

private lemma choose_order {a b N : ℕ} (h : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma factorial_order {l r a b : ℕ} (hs : l + r = a + b)
    (h : min a b ≤ min l r) : l ! * r ! ≤ a ! * b ! := by
  have hc (x y : ℕ) : (x + y).choose (min x y) * (x ! * y !) = (x + y)! := by
    rcases le_total x y with ht | ht
    · rw [min_eq_left ht, Nat.choose_symm_add, ← mul_assoc,
        Nat.add_choose_mul_factorial_mul_factorial]
    · rw [min_eq_right ht, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
  have he := hc l r
  rw [hs, ← hc a b] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show min a b ≤ a + b by omega))
  exact (Nat.mul_le_mul_right _ (choose_order h (show min l r ≤ (a + b)/2 by omega))).trans he.le

lemma rest_lt {m n k x y l r a b : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hl : k = l + r + 1) (ha : k = a + b + 1)
    (hx : x = m + l + 1) (hy : y = n + a + 1) (h : min a b ≤ min l r) :
    rest y a b < rest x l r := by
  by_contra! he
  have h₁ : (m + 1) ^ (k - 1) ≤ prodI m l * prodI x r := by
    rw [show k - 1 = l + r by omega, pow_add]
    exact Nat.mul_le_mul (pow_le_prodI _ _)
      ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 1) r).trans (pow_le_prodI _ _))
  have h₂ : prodI n a * prodI y b ≤ (n + k) ^ (k - 1) := by
    rw [show k - 1 = a + b by omega, pow_add]
    exact Nat.mul_le_mul ((prodI_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
      ((prodI_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _))
  rw [rest_prod hx] at h₁
  rw [rest_prod hy] at h₂
  have ht := h₁.trans
    ((Nat.mul_le_mul (factorial_order (by omega : l + r = a + b) h) he).trans h₂)
  exact (Nat.pow_le_pow_iff_left (by omega : k - 1 ≠ 0) |>.mp ht).not_gt (by omega)

private lemma closer {m n k x y l r a b : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hl : k = l + r + 1) (ha : k = a + b + 1)
    (hx : x = m + l + 1) (hy : y = n + a + 1) (he : rest x l r = rest y a b) :
    min l r < min a b :=
  lt_of_not_ge fun h ↦ (rest_lt hk hm hl ha hx hy h).ne he.symm

lemma harm_lt {L i j : ℕ} (h : i < j) (hj : j ≤ L) :
    harm L i < harm L j := by
  have step (t : ℕ) (ht : t < L) : harm L t < harm L (t + 1) := by
    rw [harm]
    exact Nat.lt_add_of_pos_right (Nat.div_pos ht (by omega))
  induction h with
  | refl => exact step i hj
  | step h ih => exact (ih (by omega)).trans (step _ hj)

private lemma harm_bound (L i : ℕ) : harm L i ≤ i * L := by
  induction i with
  | zero => simp [harm]
  | succ i ih =>
    rw [harm, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.div_le_self _ _)

private lemma abs_delta {L l r : ℕ} (hl : l ≤ L) (hr : r ≤ L) :
    |delta L l r| = (harm L (max l r) : ℤ) - harm L (min l r) := by
  unfold delta
  rcases lt_trichotomy l r with h | h | h
  · have hh := harm_lt h hr
    rw [max_eq_right h.le, min_eq_left h.le, abs_of_nonneg (by omega)]
  · simp [h]
  · have hh := harm_lt h hl
    rw [max_eq_left h.le, min_eq_right h.le, abs_of_nonpos (by omega)]
    ring

lemma delta_bound {L l r : ℕ} (hl : l ≤ L) (hr : r ≤ L) :
    |delta L l r| ≤ (L : ℤ) ^ 2 := by
  rw [abs_delta hl hr]
  have h := (harm_bound L (max l r)).trans (Nat.mul_le_mul_right L (max_le hl hr))
  rw [sq]
  omega

/-- 首项抵消时，两个归一化余积相同。更靠边的一项有更大的调和差绝对值。 -/
theorem second_ne {m n k x y l r a b L : ℕ}
    (hk : 2 ≤ k) (hm : n + k ≤ m) (hl : k = l + r + 1) (ha : k = a + b + 1)
    (hx : x = m + l + 1) (hy : y = n + a + 1) (hL : k ≤ L)
    (he : rest x l r = rest y a b) :
    (x : ℤ) * delta L l r ≠ (y : ℤ) * delta L a b := by
  have h := closer hk hm hl ha hx hy he
  have h₁ := harm_lt h (by omega : min a b ≤ L)
  have h₂ := harm_lt (by omega : max a b < max l r) (by omega : max l r ≤ L)
  have hh : |delta L a b| < |delta L l r| := by
    rw [abs_delta (by omega) (by omega), abs_delta (by omega) (by omega)]
    omega
  intro eq
  have h₃ := congrArg abs eq
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h₃
  exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by omega : (y : ℤ) ≤ x) hh
    (abs_nonneg _) (by omega)).ne h₃.symm

private lemma sq_dvd_bound {g L x y A B : ℤ} (hL : 0 ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : |A| ≤ L ^ 2) (hb : |B| ≤ L ^ 2)
    (hp : 0 < L) (hne : x * A ≠ y * B) (hd : g ^ 2 ∣ L * (x * A - y * B)) :
    g ^ 2 ≤ L ^ 3 * (x + y) := by
  have ht : 0 < |L * (x * A - y * B)| :=
    abs_pos.mpr (mul_ne_zero hp.ne' (sub_ne_zero.mpr hne))
  calc
    g ^ 2 ≤ |L * (x * A - y * B)| := by
      apply Int.le_of_dvd ht
      rcases le_total 0 (L * (x * A - y * B)) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg]
    _ ≤ L * (x * L ^ 2 + y * L ^ 2) := by
      rw [abs_mul, abs_of_nonneg hL]
      apply mul_le_mul_of_nonneg_left _ hL
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hx) (mul_le_mul_of_nonneg_left hb hy)
    _ = _ := by ring

lemma first_dvd {L x y A B F G g : ℤ} (hx : g ∣ x) (hy : g ∣ y)
    (hf : ∃ u, L * F = L + x * u) (hg : ∃ v, L * G = L + y * v)
    (he : x * A * F = y * B * G) : g ^ 2 ∣ L * (x * A - y * B) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  have hd : L * (x * A - y * B) = y ^ 2 * (B * v) - x ^ 2 * (A * u) := by
    linear_combination L * he - x * A * hu + y * B * hv
  rw [hd]
  exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy 2) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _)

private lemma second_dvd {L x y A B F G g : ℤ} (hx : g ∣ x) (hy : g ∣ y)
    (hf : ∃ u, L ^ 2 * F = L ^ 2 + x * L * A + x ^ 2 * u)
    (hg : ∃ v, L ^ 2 * G = L ^ 2 + y * L * B + y ^ 2 * v)
    (he : F = G) : g ^ 2 ∣ L * (x * A - y * B) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  have hd : L * (x * A - y * B) = y ^ 2 * v - x ^ 2 * u := by
    linear_combination L ^ 2 * he - hu + hv
  rw [hd]
  exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy 2) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _)

private def weight (l t c : ℕ) : ℤ := (-1) ^ l * t * c

private lemma weight_abs (l t c : ℕ) : |weight l t c| = (t : ℤ) * c := by
  simp [weight, abs_mul, abs_pow]

private lemma weight_mul (l t c x r : ℕ) :
    weight l t c * signedRest x l r = (t : ℤ) * c * rest x l r := by
  have h : (-1 : ℤ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  unfold weight signedRest
  linear_combination (t : ℤ) * c * rest x l r * h

private lemma weight_bound {t k i : ℕ} (l : ℕ) (hi : i ≤ k - 1) (ht : t ∣ Nat.lcmUpto k) :
    |weight l t ((k - 1).choose i)| ≤ (Nat.lcmUpto k : ℤ) ^ 2 := by
  rw [weight_abs, sq]
  exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd (Nat.lcmUpto_pos _) ht)
    (Nat.le_of_dvd (Nat.lcmUpto_pos _) (coeff_dvd hi))

lemma rest_abs (x l r : ℕ) : |signedRest x l r| = rest x l r := by
  simp [signedRest, abs_mul, abs_pow]

/-- 所有跨段公因数的平方界，包括首项为零的情形。 -/
theorem cross_square {m n k x y g : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k)) (hgx : g ∣ x) (hgy : g ∣ y) :
    g ^ 2 ≤ (Nat.lcmUpto k) ^ 3 * (x + y) := by
  simp only [mem_Ioc] at hx hy
  let l := x - m - 1
  let r := m + k - x
  let a := y - n - 1
  let b := n + k - y
  have hl : k = l + r + 1 := by unfold l r; omega
  have ha : k = a + b + 1 := by unfold a b; omega
  have ex : x = m + l + 1 := by unfold l; omega
  have ey : y = n + a + 1 := by unfold a; omega
  let L := Nat.lcmUpto k
  have hp : 0 < (L : ℤ) := by exact_mod_cast Nat.lcmUpto_pos _
  have hL : k ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos _) (upto (by omega) le_rfl)
  obtain ⟨t,ht,dt,et⟩ := scale (by omega : 0 < k) m
  obtain ⟨u,hu,du,eu⟩ := scale (by omega : 0 < k) n
  let A := weight l t ((k - 1).choose a)
  let B := weight a u ((k - 1).choose l)
  have e : (x : ℤ) * A * signedRest x l r = (y : ℤ) * B * signedRest y a b := by
    unfold A B
    rw [mul_assoc, mul_assoc (y : ℤ), weight_mul, weight_mul]
    have ee : x * (t * (k - 1).choose a * rest x l r) =
        y * (u * (k - 1).choose l * rest y a b) := by
      calc
        _ = x * rest x l r * t * (k - 1).choose a := by ring
        _ = lcmInterval m k * (k - 1).choose l * (k - 1).choose a := by
          rw [← at_member hl ex, et]; ring
        _ = _ := by rw [he, eu, mul_right_comm _ ((k - 1).choose l),
                        mul_right_comm _ u, at_member ha ey]; ring
    exact_mod_cast ee
  have f := expansion hl (by omega : l < x)
  have h := expansion ha (by omega : a < y)
  have dx : (g : ℤ) ∣ x := by exact_mod_cast hgx
  have dy : (g : ℤ) ∣ y := by exact_mod_cast hgy
  suffices (g : ℤ) ^ 2 ≤ (L : ℤ) ^ 3 * (x + y) by exact_mod_cast this
  by_cases hz : (x : ℤ) * A = (y : ℤ) * B
  · have hn : (x : ℤ) * A ≠ 0 := by
      have hca := Nat.choose_pos (show a ≤ k - 1 by omega)
      have hxp : 0 < x := by omega
      unfold A weight
      positivity
    rw [← hz] at e
    have hf := mul_left_cancel₀ hn e
    have eq := congrArg abs hf
    rw [rest_abs, rest_abs, Nat.cast_inj] at eq
    exact sq_dvd_bound hp.le (by positivity) (by positivity)
      (delta_bound (by omega) (by omega)) (delta_bound (by omega) (by omega)) hp
      (second_ne hk hm hl ha ex ey hL eq) (second_dvd dx dy f.2 h.2 hf)
  · exact sq_dvd_bound hp.le (by positivity) (by positivity)
      (weight_bound l (by omega) dt) (weight_bound a (by omega) du) hp hz
      (first_dvd dx dy f.1 h.1 e)

/-- 不用预先选择匹配。每个公共素数幂都自动满足同一个平方界。 -/
theorem power_square {m n k p e : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hp : p.Prime) (he' : 0 < e)
    (hd : p ^ e ∣ lcmInterval m k) :
    (p ^ e) ^ 2 ≤ (Nat.lcmUpto k) ^ 3 * (m + n + 2 * k) := by
  obtain ⟨x,hx,hg⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hd
  rw [he] at hd
  obtain ⟨y,hy,hh⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he' hd
  apply (cross_square hk hm he hx hy hg hh).trans
  simp only [mem_Ioc] at hx hy
  exact Nat.mul_le_mul_left _ (by omega)

/-! ### 从每个位置的上界反推所有位置的下界 -/

/-- 一行的最小公倍数恢复原项。单向整除已足够。 -/
theorem recover {n k x : ℕ} (hd : x ∣ lcmInterval n k) :
    (Ioc n (n + k)).lcm (Nat.gcd x) = x := by
  apply Nat.dvd_antisymm (Finset.lcm_dvd fun y _ ↦ Nat.gcd_dvd_left _ _)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  obtain ⟨y,hy,h⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (Nat.pos_of_ne_zero hz) (he.trans hd)
  exact (Nat.dvd_gcd he h).trans (Finset.dvd_lcm (f := Nat.gcd x) hy)

/-- 行恢复与单向整除等价，两段的长度可独立指定。 -/
theorem recover_iff {m n k r : ℕ} :
    lcmInterval m r ∣ lcmInterval n k ↔
      ∀ x ∈ Ioc m (m + r), (Ioc n (n + k)).lcm (Nat.gcd x) = x := by
  constructor
  · intro hd x hx
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hx
    exact recover ((dvd_lcmInterval h₁ h₂).trans hd)
  · intro h
    apply Finset.lcm_dvd
    intro x hx
    refine (h x hx).symm.dvd.trans (Finset.lcm_dvd ?_)
    intro y hy
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hy
    exact (Nat.gcd_dvd_right _ _).trans (dvd_lcmInterval h₁ h₂)

/-- 整个矩阵保留相等问题的全部信息。 -/
theorem eq_iff_matrix {m n k r : ℕ} :
    lcmInterval m r = lcmInterval n k ↔
      (∀ x ∈ Ioc m (m + r), (Ioc n (n + k)).lcm (Nat.gcd x) = x) ∧
      (∀ y ∈ Ioc n (n + k), (Ioc m (m + r)).lcm (Nat.gcd y) = y) := by
  rw [← recover_iff, ← recover_iff]
  exact ⟨fun h ↦ ⟨h.dvd, h.symm.dvd⟩, fun h ↦ Nat.dvd_antisymm h.1 h.2⟩

/-- 给定一行其余各格的上界，强制指定这一格的大小。 -/
theorem force_entry {n k x y s B : ℕ} (hd : x ∣ lcmInterval n k)
    (hy : y ∈ Ioc n (n + k))
    (h : ∀ z ∈ Ioc n (n + k), z ≠ y → (x.gcd z) ^ s ≤ B) :
    x ^ s ≤ B ^ (k - 1) * (x.gcd y) ^ s := by
  let S := Ioc n (n + k)
  have hdiv : x ∣ ∏ z ∈ S, x.gcd z := by
    exact (recover hd).symm.dvd.trans (Finset.lcm_dvd fun z hz ↦ dvd_prod_of_mem (Nat.gcd x) hz)
  have hpos : 0 < ∏ z ∈ S, x.gcd z := by
    apply prod_pos
    intro z hz
    have hh := (mem_Ioc.mp hz).1
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  have hle := Nat.pow_le_pow_left (Nat.le_of_dvd hpos hdiv) s
  rw [← Finset.prod_pow, ← prod_erase_mul _ _ hy] at hle
  apply hle.trans
  apply Nat.mul_le_mul_right
  have he : #(S.erase y) = k - 1 := by
    rw [card_erase_of_mem hy, Nat.card_Ioc, Nat.add_sub_cancel_left]
  rw [← he]
  exact prod_le_pow_card _ _ _ fun z hz ↦ h z (mem_erase.mp hz).2 (mem_erase.mp hz).1

/-- 高阶上界足够强时，每一对位置都必须共有超过 k 的素数幂。 -/
theorem common_power {n k x y s B : ℕ} (hd : x ∣ lcmInterval n k)
    (hy : y ∈ Ioc n (n + k))
    (h : ∀ z ∈ Ioc n (n + k), z ≠ y → (x.gcd z) ^ s ≤ B)
    (ht : B ^ (k - 1) * (Nat.lcmUpto k) ^ s < x ^ s) :
    ∃ p e : ℕ, p.Prime ∧ k < p ^ e ∧ p ^ e ∣ x ∧ p ^ e ∣ y := by
  by_contra! hh
  have hg : x.gcd y ∣ Nat.lcmUpto k := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpw
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hpw
    exact upto (pow_pos hp.pos e) (le_of_not_gt fun hgt ↦ hh p e hp hgt h₁ h₂)
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.lcmUpto_pos _) hg) s
  exact ht.not_ge ((force_entry hd hy h).trans (Nat.mul_le_mul_left _ hl))

private lemma unique_multiple {m k x y q : ℕ} (hq : k < q)
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc m (m + k)) (h₁ : q ∣ x) (h₂ : q ∣ y) :
    x = y := by
  simp only [mem_Ioc] at hx hy
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < y - x) (Nat.dvd_sub h₂ h₁)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < x - y) (Nat.dvd_sub h₁ h₂)
    omega

/-- 同一素数即使用不同的幂，也不能同时见证两格。 -/
theorem unique_pair {n m k p e f x y u v : ℕ}
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k))
    (hu : u ∈ Ioc m (m + k)) (hv : v ∈ Ioc n (n + k))
    (he : k < p ^ e) (hf : k < p ^ f)
    (h₁ : p ^ e ∣ x) (h₂ : p ^ e ∣ y) (h₃ : p ^ f ∣ u) (h₄ : p ^ f ∣ v) :
    x = u ∧ y = v := by
  rcases le_total e f with h | h
  · have d := Nat.pow_dvd_pow p h
    exact ⟨unique_multiple he hx hu h₁ (d.trans h₃), unique_multiple he hy hv h₂ (d.trans h₄)⟩
  · have d := Nat.pow_dvd_pow p h
    exact ⟨unique_multiple hf hx hu (d.trans h₁) h₃, unique_multiple hf hy hv (d.trans h₂) h₄⟩

/-- 高度超过显式阈值后，高阶公因数界强制每一格有自己的素数。 -/
theorem prime_count {m n k s D J : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k ∣ lcmInterval n k) (hs : D * (k - 1) < s)
    (ht : (J * 2 ^ D) ^ (k - 1) * (Nat.lcmUpto k) ^ s ≤ m)
    (hbound : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k),
      (Nat.gcd x y) ^ s ≤ J * (m + k) ^ D) :
    k ^ 2 ≤ #(lcmInterval m k).primeFactors := by
  let S := Ioc m (m + k) ×ˢ Ioc n (n + k)
  have key (x : ℕ) (hx : x ∈ Ioc m (m + k)) :
      (J * (m + k) ^ D) ^ (k - 1) * (Nat.lcmUpto k) ^ s < x ^ s := by
    have hmx := (mem_Ioc.mp hx).1
    have hxp : 0 < x := by omega
    calc
      _ ≤ (J * (2 * x) ^ D) ^ (k - 1) * (Nat.lcmUpto k) ^ s := by
        gcongr
        omega
      _ = (J * 2 ^ D) ^ (k - 1) * (Nat.lcmUpto k) ^ s * x ^ (D * (k - 1)) := by
        rw [mul_pow 2 x, ← mul_assoc, mul_pow (J * _), pow_mul]
        ring
      _ < x * x ^ (D * (k - 1)) :=
        Nat.mul_lt_mul_of_pos_right (ht.trans_lt hmx) (pow_pos hxp _)
      _ ≤ x ^ s := by rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right hxp hs
  have hh (z : ↥S) : ∃ p e : ℕ, p.Prime ∧ k < p ^ e ∧ p ^ e ∣ z.val.1 ∧ p ^ e ∣ z.val.2 := by
    obtain ⟨hx,hy⟩ := mem_product.mp z.property
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
    exact common_power ((dvd_lcmInterval hx₁ hx₂).trans he) hy
      (fun y h _ ↦ hbound _ hx y h) (key _ hx)
  choose p e hp hpow dx dy using hh
  have hmem (z : ↥S) : p z ∈ (lcmInterval m k).primeFactors := by
    obtain ⟨hx,_⟩ := mem_product.mp z.property
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
    have hn : e z ≠ 0 := by
      intro hz
      have hh' := hpow z
      rw [hz, pow_zero] at hh'
      omega
    exact Nat.mem_primeFactors.mpr ⟨hp z, (dvd_pow_self _ hn).trans
      ((dx z).trans (dvd_lcmInterval hx₁ hx₂)), (lcmInterval_pos _ _).ne'⟩
  have hinj : Function.Injective (fun z : ↥S ↦
      (⟨p z, hmem z⟩ : ↥(lcmInterval m k).primeFactors)) := by
    intro z w heq
    have h : p z = p w := congrArg Subtype.val heq
    obtain ⟨hx,hy⟩ := mem_product.mp z.property
    obtain ⟨hu,hv⟩ := mem_product.mp w.property
    have ht' := unique_pair hx hy hu hv (hpow z) (h.symm ▸ hpow w : k < p z ^ e w)
      (dx z) (dy z) (by rw [h]; exact dx w) (by rw [h]; exact dy w)
    exact Subtype.ext (Prod.ext ht'.1 ht'.2)
  simpa only [S, card_product, Nat.card_Ioc, Nat.add_sub_cancel_left, sq] using
    card_le_card_of_injective hinj

/-- 任一跨段项比的既约分子都不能太小。 -/
theorem no_small_multiplier {m n k x y u : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k))
    (hu : 0 < u) (hd : x ∣ u * y) : x < 2 * (Nat.lcmUpto k) ^ 3 * u ^ 2 := by
  have hs := cross_square hk hm he hx hy (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hg : x ∣ u * x.gcd y := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hd
  simp only [mem_Ioc] at hx hy
  have hx' : 0 < x := by omega
  have ht := Nat.le_of_dvd (Nat.mul_pos hu
    (Nat.gcd_pos_of_pos_left _ hx')) hg
  apply Nat.lt_of_mul_lt_mul_left (a := x)
  calc
    x * x ≤ (u * x.gcd y) ^ 2 := by rw [← sq]; exact Nat.pow_le_pow_left ht 2
    _ ≤ u ^ 2 * ((Nat.lcmUpto k) ^ 3 * (x + y)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hs
    _ < u ^ 2 * ((Nat.lcmUpto k) ^ 3 * (2 * x)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega)
        (pow_pos (Nat.lcmUpto_pos _) _)) (pow_pos hu _)
    _ = x * (2 * (Nat.lcmUpto k) ^ 3 * u ^ 2) := by ring

end Erdos677.Cross
