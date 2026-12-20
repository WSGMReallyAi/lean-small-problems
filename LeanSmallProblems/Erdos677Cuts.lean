module

public import LeanSmallProblems.Erdos677Gcd

/-!
# Erdős 677 的比例限制和割不等式

右段长 r，左段长 k ≤ r。只假设右段最小公倍数整除左段。
把公因数超过平方根界的行限制在同一等差数列，再同时估计任意行列子集。
见 notes/erdos677-cuts.md。
-/

@[expose] public section
namespace Erdos677.Cuts
open Finset
open scoped Nat

/-- 若一组选中的行都整除 B，则只付一次阶乘因子。 -/
theorem subset_bound {m r B : ℕ} (hr : 0 < r) (hB : 0 < B)
    {S : Finset ℕ} (hs : S ⊆ Ioc m (m + r)) (hd : ∀ x ∈ S, x ∣ B) :
    (m + 1) ^ #S ≤ (r - 1)! * B := by
  let Z := Ioc m (m + r) \ S
  have hz : 0 < ∏ x ∈ Z, x := by
    apply prod_pos
    intro x hx
    exact Nat.zero_lt_of_lt (mem_Ioc.mp (mem_sdiff.mp hx).1).1
  have hh : lcmInterval m r ∣ (∏ x ∈ Z, x) * B := by
    apply Finset.lcm_dvd
    intro x hx
    by_cases h : x ∈ S
    · exact dvd_mul_of_dvd_right (hd x h) _
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem id (mem_sdiff.mpr ⟨hx,h⟩)) _
  have hp := (prod_dvd_factorial_mul_lcmInterval' hr m).trans
    (Nat.mul_dvd_mul_left _ hh)
  rw [← prod_sdiff (f := fun x ↦ x) hs, mul_left_comm ((r - 1)!) _ B] at hp
  have h := Nat.dvd_of_mul_dvd_mul_left hz hp
  have hle : ∏ _x ∈ S, (m + 1) ≤ ∏ x ∈ S, x :=
    prod_le_prod fun _ hx ↦ Nat.succ_le_of_lt (mem_Ioc.mp (hs hx)).1
  rw [prod_const] at hle
  exact hle.trans (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hB) h)

private lemma distance {m r u x : ℕ} (hu : u ∈ Ioc m (m + r)) (hx : x ∈ Ioc m (m + r)) :
    |(u : ℤ) - x| ≤ r := by
  simp only [mem_Ioc] at hu hx
  rw [abs_sub_le_iff]
  omega

/-- 选中 (x,y) 的既约比 a/b。离开该比例的格的公因数整除非零线性式。 -/
theorem off_line {m n k r x y u v a b : ℕ} (hk : k ≤ r)
    (hx : x ∈ Ioc m (m + r)) (hy : y ∈ Ioc n (n + k))
    (hu : u ∈ Ioc m (m + r)) (hv : v ∈ Ioc n (n + k))
    (eq : b * x = a * y) (hb : b ≤ a) (hne : b * u ≠ a * v) :
    u.gcd v ≤ 2 * a * r := by
  have hd : (u.gcd v : ℤ) ∣ (b : ℤ) * u - (a : ℤ) * v := by
    apply dvd_sub
    · exact_mod_cast dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) b
    · exact_mod_cast dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) a
  have hl : (0 : ℤ) < |(b : ℤ) * u - (a : ℤ) * v| :=
    abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have ht : (u.gcd v : ℤ) ≤ |(b : ℤ) * u - (a : ℤ) * v| := by
    apply Int.le_of_dvd hl
    rcases le_total 0 ((b : ℤ) * u - (a : ℤ) * v) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, dvd_neg]
  have he : (b : ℤ) * u - (a : ℤ) * v = b * ((u : ℤ) - x) - a * ((v : ℤ) - y) := by
    have h : (b : ℤ) * x = (a : ℤ) * y := by exact_mod_cast eq
    linear_combination h
  rw [he] at ht
  have hh := ht.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hh
  have hu' := distance hu hx
  have hv' := distance hv hy
  have hle : (u.gcd v : ℤ) ≤ 2 * a * r := by
    calc
      _ ≤ _ := hh
      _ ≤ (a : ℤ) * r + a * r := by gcongr; omega
      _ = _ := by ring
  exact_mod_cast hle

/-- 删除所有 a 的倍数，留下的行数至少为 r - 1 - ⌊(r - 1)/a⌋。 -/
def keep (m r a : ℕ) := (Ioc m (m + r)).filter fun u ↦ ¬ a ∣ u

theorem keep_count {m r a : ℕ} (ha : 0 < a) :
    r ≤ #(keep m r a) + ((r - 1) / a + 1) := by
  let A := (Ioc m (m + r)).filter fun u ↦ a ∣ u
  have hh : #A ≤ # (Ioc (m / a) ((m + r) / a)) := by
    apply card_le_card_of_injOn (fun u ↦ u / a)
    · intro u hu
      obtain ⟨h,hd⟩ := mem_filter.mp hu
      obtain ⟨hm,hr⟩ := mem_Ioc.mp h
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ha).mpr (by rwa [Nat.div_mul_cancel hd]),
        Nat.div_le_div_right hr⟩
    · intro x hx y hy he
      change x / a = y / a at he
      have h := congrArg (· * a) he
      rwa [Nat.div_mul_cancel (mem_filter.mp hx).2, Nat.div_mul_cancel (mem_filter.mp hy).2] at h
  rw [Nat.card_Ioc] at hh
  have hd : (m + r) / a ≤ m / a + (r - 1) / a + 1 := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, Nat.add_mul, Nat.add_mul, one_mul]
    have h₁ := Nat.div_add_mod m a
    have h₂ := Nat.div_add_mod (r - 1) a
    rw [mul_comm a] at h₁ h₂
    have := Nat.mod_lt m ha
    have := Nat.mod_lt (r - 1) ha
    omega
  have he : #A + #(keep m r a) = r := by
    unfold A keep
    rw [card_filter_add_card_filter_not, Nat.card_Ioc, Nat.add_sub_cancel_left]
  have := Nat.zero_le ((r - 1) / a)
  omega

private lemma reduced {m n k r x y : ℕ} (hm : n + k ≤ m)
    (hx : x ∈ Ioc m (m + r)) (hy : y ∈ Ioc n (n + k)) :
    let a := x / x.gcd y
    let b := y / x.gcd y
    2 ≤ a ∧ b ≤ a ∧ b * x = a * y ∧ a.Coprime b ∧ a * x.gcd y = x := by
  intro a b
  simp only [mem_Ioc] at hx hy
  have hg := Nat.gcd_pos_of_pos_left y (by omega : 0 < x)
  have ha : a * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b * x.gcd y = y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₁ : b < a := Nat.lt_of_mul_lt_mul_right (by rw [hb, ha]; omega)
  have h₂ : b ≠ 0 := by intro h; rw [h, zero_mul] at hb; omega
  refine ⟨lt_of_le_of_lt (Nat.pos_of_ne_zero h₂) h₁, h₁.le, ?_, Nat.coprime_div_gcd_div_gcd hg, ha⟩
  linear_combination a * hb - b * ha

private lemma keep_bound {m n k r x y u v : ℕ} (hk : k ≤ r) (hm : n + k ≤ m)
    (hx : x ∈ Ioc m (m + r)) (hy : y ∈ Ioc n (n + k))
    (hu : u ∈ keep m r (x / x.gcd y)) (hv : v ∈ Ioc n (n + k)) :
    u.gcd v ≤ 2 * (x / x.gcd y) * r := by
  obtain ⟨_, hb, he, hc, _⟩ := reduced hm hx hy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  apply off_line hk hx hy h₁ hv he hb
  intro h
  exact h₂ (hc.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _))

/-- 每一个既约分子都给出右起点上界。右段可以比左段长。 -/
theorem slope_bound {m n k r x y : ℕ} (hr : 2 ≤ r) (hk : k ≤ r) (hm : n + k ≤ m)
    (hd : lcmInterval m r ∣ lcmInterval n k)
    (hx : x ∈ Ioc m (m + r)) (hy : y ∈ Ioc n (n + k)) :
    (m + 1) ^ (r / 2) ≤ (r - 1)! * 4 ^ (2 * (x / x.gcd y) * r) := by
  let a := x / x.gcd y
  have ha : 2 ≤ a := (reduced hm hx hy).1
  have hc := keep_count (m := m) (r := r) (a := a) (by omega)
  have hh : (r - 1) / a ≤ (r - 1) / 2 :=
    Nat.div_le_div_left ha (by omega)
  let B := 2 * a * r
  have hall : ∀ u ∈ keep m r a, u ∣ Nat.lcmUpto B := by
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp (mem_filter.mp hu).1
    have he := Cross.recover ((dvd_lcmInterval hu₁ hu₂).trans hd)
    refine he.symm.dvd.trans (Finset.lcm_dvd ?_)
    intro v hv
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval (Nat.gcd_pos_of_pos_left _ (by omega))
      (by rw [zero_add]; exact keep_bound hk hm hx hy hu hv)
  exact (Nat.pow_le_pow_right (by omega : 0 < m + 1) (by omega : r / 2 ≤ #(keep m r a))).trans
    ((subset_bound (by omega : 0 < r) (Nat.lcmUpto_pos B)
      (fun _ h ↦ (mem_filter.mp h).1) hall).trans
      (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow B)))

/-- 大公因数所在的行被一个等差数列覆盖。 -/
theorem clean_rows {m n k r t : ℕ} (hr : 2 ≤ r) (hk : k ≤ r) (hm : n + k ≤ m)
    (hd : lcmInterval m r ∣ lcmInterval n k) (ht : 0 < t)
    (htall : (r - 1)! * 4 ^ (2 * t * r) < (m + 1) ^ (r / 2)) :
    ∃ S ⊆ Ioc m (m + r), r ≤ #S + ((r - 1) / t + 1) ∧
      ∀ u ∈ S, ∀ v ∈ Ioc n (n + k), (Nat.gcd u v) ^ 2 ≤ 2 * (m + r) * r := by
  by_cases h : ∀ x ∈ Ioc m (m + r), ∀ y ∈ Ioc n (n + k),
      (Nat.gcd x y) ^ 2 ≤ 2 * (m + r) * r
  · exact ⟨_, Subset.rfl,
      by rw [Nat.card_Ioc, Nat.add_sub_cancel_left]; exact Nat.le_add_right _ _, h⟩
  push Not at h
  obtain ⟨x,hx,y,hy,hg⟩ := h
  let a := x / x.gcd y
  have ha : t < a := by
    by_contra! hle
    apply htall.not_ge
    exact (slope_bound hr hk hm hd hx hy).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hle))))
  have hc := keep_count (m := m) (r := r) (a := a) (by omega)
  have hh : (r - 1) / a ≤ (r - 1) / t := Nat.div_le_div_left ha.le ht
  refine ⟨keep m r a, fun _ h ↦ (mem_filter.mp h).1, by omega, ?_⟩
  intro u hu v hv
  have hb : u.gcd v * x.gcd y ≤ 2 * (m + r) * r := by
    have he : a * x.gcd y = x := (reduced hm hx hy).2.2.2.2
    calc
      _ ≤ 2 * a * r * x.gcd y := Nat.mul_le_mul_right _ (keep_bound hk hm hx hy hu hv)
      _ = 2 * (a * x.gcd y) * r := by ring
      _ ≤ _ := by rw [he]; gcongr; exact (mem_Ioc.mp hx).2
  have hlt : u.gcd v < x.gcd y := by
    rw [sq] at hg
    exact Nat.lt_of_mul_lt_mul_right (hb.trans_lt hg)
  rw [sq]
  exact (Nat.mul_le_mul_left _ hlt.le).trans hb

/-- 行 x 中落在 T 之外、公因数含有超过 H 的素数幂的列。 -/
def links (n k H x : ℕ) (T : Finset ℕ) :=
  (Ioc n (n + k)).filter fun y ↦ y ∉ T ∧ ¬ Nat.gcd x y ∣ Nat.lcmUpto H

def count (n k H : ℕ) (S T : Finset ℕ) := ∑ x ∈ S, #(links n k H x T)

private theorem cut_prod {m n k r H : ℕ} {S T : Finset ℕ}
    (hr : 0 < r) (hm : n + k ≤ m) (hd : lcmInterval m r ∣ lcmInterval n k)
    (hs : S ⊆ Ioc m (m + r)) (ht : T ⊆ Ioc n (n + k)) :
    (m + 1) ^ (2 * #S) ≤ ((r - 1)! * Nat.lcmUpto H) ^ 2 * ((m + 1) ^ #T) ^ 2 *
      (∏ x ∈ S, ∏ y ∈ links n k H x T, Nat.gcd x y) ^ 2 := by
  let V := ∏ y ∈ T, y
  let U := ∏ x ∈ S, ∏ y ∈ links n k H x T, Nat.gcd x y
  have hv : 0 < V := prod_pos fun _ hy ↦ Nat.zero_lt_of_lt (mem_Ioc.mp (ht hy)).1
  have hu : 0 < U := prod_pos fun _ hx ↦ prod_pos fun _ _ ↦
    Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt (mem_Ioc.mp (hs hx)).1)
  have hdiv : ∀ x ∈ S, x ∣ Nat.lcmUpto H * V * U := by
    intro x hx
    obtain ⟨hl,hr'⟩ := mem_Ioc.mp (hs hx)
    have he := Cross.recover ((dvd_lcmInterval hl hr').trans hd)
    refine he.symm.dvd.trans (Finset.lcm_dvd ?_)
    intro y hy
    by_cases ht' : y ∈ T
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((Nat.gcd_dvd_right x y).trans (dvd_prod_of_mem (fun y ↦ y) ht')) _) _
    by_cases hg : Nat.gcd x y ∣ Nat.lcmUpto H
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _
    apply dvd_mul_of_dvd_right
    have hy' : y ∈ links n k H x T := mem_filter.mpr ⟨hy,ht',hg⟩
    exact (dvd_prod_of_mem (Nat.gcd x) hy').trans
      (dvd_prod_of_mem (fun u ↦ ∏ v ∈ links n k H u T, Nat.gcd u v) hx)
  have h := subset_bound hr (Nat.mul_pos (Nat.mul_pos (Nat.lcmUpto_pos H) hv) hu) hs hdiv
  have hv' : V ≤ (m + 1) ^ #T := prod_le_pow_card _ _ _ fun _ hy ↦
    (mem_Ioc.mp (ht hy)).2.trans (hm.trans (Nat.le_succ _))
  rw [mul_comm 2, pow_mul]
  apply (Nat.pow_le_pow_left h 2).trans
  rw [← mul_assoc, ← mul_assoc, mul_pow, mul_pow]
  gcongr

/-- 只有跨过割的格子需要单独付出公因数。T 内的列只需各用一次。 -/
theorem cut {m n k r H B : ℕ} {S T : Finset ℕ}
    (hr : 0 < r) (hm : n + k ≤ m) (hd : lcmInterval m r ∣ lcmInterval n k)
    (hs : S ⊆ Ioc m (m + r)) (ht : T ⊆ Ioc n (n + k))
    (hb : ∀ x ∈ S, ∀ y ∈ Ioc n (n + k), (Nat.gcd x y) ^ 2 ≤ B) :
    (m + 1) ^ (2 * #S) ≤ ((r - 1)! * Nat.lcmUpto H) ^ 2 *
      ((m + 1) ^ #T) ^ 2 * B ^ count n k H S T := by
  apply (cut_prod (H := H) hr hm hd hs ht).trans
  apply Nat.mul_le_mul_left
  unfold count
  rw [← prod_pow, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro x hx
  rw [← prod_pow]
  exact prod_le_pow_card _ _ _ fun y hy ↦ hb x hx y (mem_filter.mp hy).1

/-- 给定整数误差 D，把乘法界化为整数容量的割不等式。 -/
theorem deficiency {m n k r H D : ℕ} {S T : Finset ℕ}
    (hr : 0 < r) (hm' : 0 < m) (hm : n + k ≤ m)
    (hd : lcmInterval m r ∣ lcmInterval n k)
    (hs : S ⊆ Ioc m (m + r)) (ht : T ⊆ Ioc n (n + k))
    (hb : ∀ x ∈ S, ∀ y ∈ Ioc n (n + k), (Nat.gcd x y) ^ 2 ≤ 2 * (m + r) * r)
    (hD : ((r - 1)! * Nat.lcmUpto H) ^ 2 * (2 * r ^ 2) ^ (2 * r) ≤ (m + 1) ^ D) :
    2 * #S ≤ 2 * #T + count n k H S T + D := by
  have hc := card_le_card hs
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hc
  let e := count n k H S T
  rcases le_total (2 * r) e with he | he
  · change 2 * #S ≤ 2 * #T + e + D
    omega
  have hh : 2 * (m + r) * r ≤ 2 * r ^ 2 * (m + 1) := by
    have : m ≤ r * m := Nat.le_mul_of_pos_left m hr
    nlinarith [Nat.mul_le_mul_right r this]
  let F := (r - 1)! * Nat.lcmUpto H
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < m + 1)).mp
  calc
    _ ≤ _ := cut (H := H) hr hm hd hs ht hb
    _ ≤ F ^ 2 * ((m + 1) ^ #T) ^ 2 * (2 * r ^ 2 * (m + 1)) ^ e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh e)
    _ = (m + 1) ^ (2 * #T + e) * (F ^ 2 * (2 * r ^ 2) ^ e) := by
      rw [mul_pow (2 * r ^ 2) (m + 1), pow_add, mul_comm 2 (#T), pow_mul]
      ring
    _ ≤ (m + 1) ^ (2 * #T + e) * (m + 1) ^ D :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (F ^ 2)
        (Nat.pow_le_pow_right (by positivity : 0 < 2 * r ^ 2) he)).trans hD)
    _ = _ := (pow_add _ _ _).symm

/-- 在同一批行上，每个割都满足同一误差界。 -/
theorem all_cuts {m n k r H t D : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hkr : k ≤ r)
    (hm : n + k ≤ m) (hd : lcmInterval m r ∣ lcmInterval n k)
    (ht : 0 < t) (htall : (r - 1)! * 4 ^ (2 * t * r) < (m + 1) ^ (r / 2))
    (hD : ((r - 1)! * Nat.lcmUpto H) ^ 2 * (2 * r ^ 2) ^ (2 * r) ≤ (m + 1) ^ D) :
    ∃ A ⊆ Ioc m (m + r), r ≤ #A + ((r - 1) / t + 1) ∧
      ∀ S ⊆ A, ∀ T ⊆ Ioc n (n + k), 2 * #S ≤ 2 * #T + count n k H S T + D := by
  obtain ⟨A,ha,hc,hb⟩ := clean_rows hr hkr hm hd ht htall
  refine ⟨A,ha,hc,?_⟩
  intro S hs T hT
  exact deficiency (by omega) (by omega) hm hd (hs.trans ha) hT
    (fun x hx ↦ hb x (hs hx)) hD

/-- 每个计入的格都能选出一个素数幂。 -/
theorem witness {H x y : ℕ} (h : ¬ Nat.gcd x y ∣ Nat.lcmUpto H) :
    ∃ p e : ℕ, p.Prime ∧ H < p ^ e ∧ p ^ e ∣ x ∧ p ^ e ∣ y := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p,e,hp,hd,hn⟩ := h
  refine ⟨p,e,hp,?_,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩
  by_contra! he
  apply hn
  rw [← lcmInterval_zero_eq_lcmUpto, ← zero_add H]
  exact dvd_lcmInterval (pow_pos hp.pos _) (by simpa using he)

/-- 不同的格用不同的素数，即使两段不等长。 -/
theorem count_le_primes {m n k r H : ℕ} {S T : Finset ℕ}
    (hr : 0 < r) (hk : k ≤ r) (hH : r ≤ H) (hs : S ⊆ Ioc m (m + r)) :
    count n k H S T ≤ #(lcmInterval m r).primeFactors := by
  let Z := S.sigma fun x ↦ links n k H x T
  have hxy (z : ↥Z) : z.val.1 ∈ Ioc m (m + r) ∧ z.val.2 ∈ Ioc n (n + r) := by
    obtain ⟨hx,hy⟩ := mem_sigma.mp z.property
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hy).1
    exact ⟨hs hx, mem_Ioc.mpr ⟨hl, hu.trans (Nat.add_le_add_left hk n)⟩⟩
  have hh (z : ↥Z) : ∃ p e : ℕ, p.Prime ∧ H < p ^ e ∧ p ^ e ∣ z.val.1 ∧ p ^ e ∣ z.val.2 :=
    witness (mem_filter.mp (mem_sigma.mp z.property).2).2.2
  choose p e hp hpow dx dy using hh
  have hmem (z : ↥Z) : p z ∈ (lcmInterval m r).primeFactors := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (hxy z).1
    have hn : e z ≠ 0 := by
      intro hz
      have hh' := hpow z
      rw [hz, pow_zero] at hh'
      omega
    exact Nat.mem_primeFactors.mpr ⟨hp z, (dvd_pow_self _ hn).trans
      ((dx z).trans (dvd_lcmInterval hl hu)), (lcmInterval_pos _ _).ne'⟩
  have hinj : Function.Injective (fun z : ↥Z ↦
      (⟨p z, hmem z⟩ : ↥(lcmInterval m r).primeFactors)) := by
    intro z w heq
    have h : p z = p w := congrArg Subtype.val heq
    have ht' := Cross.unique_pair (hxy z).1 (hxy z).2 (hxy w).1 (hxy w).2
      (hH.trans_lt (hpow z)) (h.symm ▸ hH.trans_lt (hpow w) : r < p z ^ e w)
      (dx z) (dy z) (by rw [h]; exact dx w) (by rw [h]; exact dy w)
    exact Subtype.ext (Sigma.ext ht'.1 (heq_of_eq ht'.2))
  simpa only [Z, card_sigma, count] using card_le_card_of_injective hinj

/-- 单向整除时右段不同素因子个数的显式下界。 -/
theorem many_primes {m n k r H t D : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hkr : k ≤ r)
    (hm : n + k ≤ m) (hd : lcmInterval m r ∣ lcmInterval n k)
    (ht : 0 < t) (htall : (r - 1)! * 4 ^ (2 * t * r) < (m + 1) ^ (r / 2))
    (hH : r ≤ H)
    (hD : ((r - 1)! * Nat.lcmUpto H) ^ 2 * (2 * r ^ 2) ^ (2 * r) ≤ (m + 1) ^ D) :
    2 * r ≤ #(lcmInterval m r).primeFactors + D + 2 * ((r - 1) / t + 1) := by
  obtain ⟨A,ha,hc,hb⟩ := all_cuts hr hk hkr hm hd ht htall hD
  have hh := hb A Subset.rfl ∅ (empty_subset _)
  rw [card_empty] at hh
  have := count_le_primes (n := n) (T := ∅) (by omega) hkr hH ha
  omega


/-- 高度足够时，任意两格中至多一格能越过平方根界。 -/
theorem pair_bound {m n k x y u v : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (ht : (k - 1)! * 4 ^ (2 * k * k) < (m + 1) ^ (k / 2))
    (hx : x ∈ Ioc m (m + k)) (hy : y ∈ Ioc n (n + k))
    (hu : u ∈ Ioc m (m + k)) (hv : v ∈ Ioc n (n + k))
    (hne : ¬ (x = u ∧ y = v)) : u.gcd v * x.gcd y ≤ 2 * (m + k) * k := by
  let a := x / x.gcd y
  let b := y / x.gcd y
  obtain ⟨_,hb,he,hc,hx'⟩ := reduced hm hx hy
  have ha : k < a := by
    by_contra! h
    exact ht.not_ge ((slope_bound hk le_rfl hm hd hx hy).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 h)))))
  have hl : b * u ≠ a * v := by
    intro h
    have hd' : a ∣ u := hc.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _)
    have hx'' : a ∣ x := ⟨_,hx'.symm⟩
    have hu' : x = u := by
      simp only [mem_Ioc] at hx hu
      rcases lt_trichotomy x u with h | h | h
      · have := Nat.le_of_dvd (by omega : 0 < u - x) (Nat.dvd_sub hd' hx'')
        omega
      · exact h
      · have := Nat.le_of_dvd (by omega : 0 < x - u) (Nat.dvd_sub hx'' hd')
        omega
    apply hne
    refine ⟨hu',Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) ?_⟩
    exact he.symm.trans ((congrArg (b * ·) hu').trans h)
  calc
    _ ≤ 2 * a * k * x.gcd y := Nat.mul_le_mul_right _ (off_line le_rfl hx hy hu hv he hb hl)
    _ = 2 * (a * x.gcd y) * k := by ring
    _ ≤ _ := by unfold a; rw [hx']; gcongr; exact (mem_Ioc.mp hx).2

private theorem single_loss {α : Type} (Z : Finset α) (g : α → ℕ) {C B : ℕ}
    (hc : 0 < C) (hb : ∀ x ∈ Z, g x ^ 2 ≤ C * B)
    (hp : ∀ x ∈ Z, ∀ y ∈ Z, y ≠ x → g y * g x ≤ B) :
    (∏ x ∈ Z, g x) ^ 2 ≤ C * B ^ #Z := by
  classical
  rcases Z.eq_empty_or_nonempty with h | h
  · simpa [h] using (show 1 ≤ C from hc)
  obtain ⟨x,hx,hm⟩ := exists_max_image Z g h
  have he : (∏ y ∈ Z.erase x, g y) ^ 2 ≤ B ^ #(Z.erase x) := by
    rw [← prod_pow]
    apply prod_le_pow_card
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    rw [sq]
    exact (Nat.mul_le_mul_left _ (hm y hy')).trans (hp x hx y hy' hne)
  calc
    _ = (∏ y ∈ Z.erase x, g y) ^ 2 * g x ^ 2 := by rw [← mul_pow,prod_erase_mul _ _ hx]
    _ ≤ B ^ #(Z.erase x) * (C * B) := Nat.mul_le_mul he (hb x hx)
    _ = _ := by rw [mul_left_comm,← pow_succ,card_erase_add_one hx]

/-- 等长相等时，平方界中的指数损失在每个割只出现一次。 -/
theorem exact_cut {m n k H : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k = lcmInterval n k)
    (ht : (k - 1)! * 4 ^ (2 * k * k) < (m + 1) ^ (k / 2))
    (hbig : ((k - 1)! * Nat.lcmUpto H) ^ 2 * (Nat.lcmUpto k) ^ 3 *
      (2 * k ^ 2) ^ (2 * k) ≤ m)
    (S : Finset ℕ) (hs : S ⊆ Ioc m (m + k)) (T : Finset ℕ) (hT : T ⊆ Ioc n (n + k)) :
    2 * #S ≤ 2 * #T + count n k H S T := by
  let Z := S.sigma fun x ↦ links n k H x T
  let g (z : Σ _x : ℕ, ℕ) := Nat.gcd z.1 z.2
  let C := (Nat.lcmUpto k) ^ 3
  let B := 2 * k ^ 2 * (m + 1)
  let F := (k - 1)! * Nat.lcmUpto H
  have hz (z) (h : z ∈ Z) : z.1 ∈ Ioc m (m + k) ∧ z.2 ∈ Ioc n (n + k) :=
    ⟨hs (mem_sigma.mp h).1,(mem_filter.mp (mem_sigma.mp h).2).1⟩
  have hB : 2 * (m + k) * k ≤ B := by
    have : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    unfold B
    nlinarith [Nat.mul_le_mul_right k this]
  have hu : (∏ z ∈ Z, g z) ^ 2 ≤ C * B ^ #Z := by
    refine single_loss Z g (pow_pos (Nat.lcmUpto_pos k) _) ?_ ?_
    · intro z h
      obtain ⟨hx,hy⟩ := hz z h
      apply (Cross.cross_square hk hm hd hx hy (Nat.gcd_dvd_left _ _)
        (Nat.gcd_dvd_right _ _)).trans
      apply Nat.mul_le_mul_left
      apply le_trans _ hB
      have := (mem_Ioc.mp hx).2
      have := (mem_Ioc.mp hy).2
      nlinarith
    · intro z h w h' hn
      exact (pair_bound hk hm hd.dvd ht (hz z h).1 (hz z h).2 (hz w h').1 (hz w h').2
        (fun he ↦ hn (Sigma.ext he.1.symm (heq_of_eq he.2.symm)))).trans hB
  have he : #Z = count n k H S T := card_sigma _ _
  rw [← he]
  have hc := card_le_card hs
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hc
  by_contra! h
  have hh : F ^ 2 * C * (2 * k ^ 2) ^ #Z ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity)
      (by omega : #Z ≤ 2 * k))).trans hbig
  have hlt : (m + 1) ^ (2 * #S) < (m + 1) ^ (2 * #S) := by
    calc
      _ ≤ F ^ 2 * ((m + 1) ^ #T) ^ 2 * (∏ z ∈ Z, g z) ^ 2 := by
        rw [prod_sigma]
        exact cut_prod (by omega) hm hd.dvd hs hT
      _ ≤ F ^ 2 * ((m + 1) ^ #T) ^ 2 * (C * B ^ #Z) := Nat.mul_le_mul_left _ hu
      _ = (m + 1) ^ (2 * #T + #Z) * (F ^ 2 * C * (2 * k ^ 2) ^ #Z) := by
        unfold B
        rw [mul_pow (2 * k ^ 2) (m + 1),pow_add,mul_comm 2 (#T),pow_mul]
        ring
      _ < (m + 1) ^ (2 * #T + #Z) * (m + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hh) (by positivity)
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) h
  exact hlt.false

end Erdos677.Cuts
