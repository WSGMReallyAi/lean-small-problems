module

public import LeanSmallProblems.Erdos677.Interpolate
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# 用二项式基同时覆盖所有大格

整值多项式的每项次数不超过 H 时，平移产生的损耗可由
lcm(1,...,H) 一次吸收。不要求格内因子避开小素数。
-/

@[expose] public section
namespace Erdos677.Packets
open Finset

theorem outside_choose {H d n j : ℕ} (hd : d ∣ n) (hj : j + 1 ≤ H) :
    d / d.gcd (Nat.lcmUpto H) ∣ n.choose (j + 1) := by
  apply (outside_iff (Nat.lcmUpto_pos H)).mpr
  have hl : j + 1 ∣ Nat.lcmUpto H := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    exact dvd_lcmInterval (Nat.succ_pos j) (by omega)
  apply dvd_trans _ (Nat.mul_dvd_mul_right hl _)
  rw [mul_comm]
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hd _

/-- Vandermonde 恒等式中只有平移次数为零的项需要保留。 -/
theorem choose_shift {H d n i : ℕ} (x : ℕ) (hd : d ∣ n) (hi : i ≤ H) :
    ((n + x).choose i : ℤ) ≡ x.choose i [ZMOD (d / d.gcd (Nat.lcmUpto H) : ℕ)] := by
  let e := d / d.gcd (Nat.lcmUpto H)
  have h : e ∣ ∑ j ∈ range i, n.choose (j + 1) * x.choose (i - (j + 1)) := by
    apply dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (outside_choose hd ((mem_range.mp hj).trans_le hi)) _
  symm
  rw [Int.modEq_iff_dvd, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ']
  simp only [Nat.choose_zero_right, tsub_zero, one_mul, Nat.cast_add, add_sub_cancel_right]
  exact_mod_cast h

def binValue {D : ℕ} (c : Box D → ℤ) (x y : ℕ) : ℤ :=
  ∑ u : Box D, c u * (x.choose u.1.val : ℤ) * (y.choose u.2.val : ℤ)

theorem binValue_mod {m n k H D : ℕ} (c : Box D → ℤ) (hd : D ≤ H)
    {z : ℕ × ℕ} (hz : z ∈ grid k) :
    binValue c (k + m) (k + n) ≡ binValue c (k - z.1) (k - z.2) [ZMOD packet m n H z] := by
  have hx := (mem_Ioc.mp (mem_product.mp hz).1).2
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).2
  have hm : cell m n z ∣ m + z.1 := Nat.gcd_dvd_left _ _
  have hn : cell m n z ∣ n + z.2 := Nat.gcd_dvd_right _ _
  apply Int.ModEq.sum
  intro u _
  have h₁ := choose_shift (k - z.1) hm (show u.1.val ≤ H by omega)
  have h₂ := choose_shift (k - z.2) hn (show u.2.val ≤ H by omega)
  rw [show m + z.1 + (k - z.1) = k + m by omega] at h₁
  rw [show n + z.2 + (k - z.2) = k + n by omega] at h₂
  exact ((Int.ModEq.refl (c u)).mul h₁).mul h₂

theorem binValue_bound {D B K A : ℕ} {c : Box D → ℤ}
    (hc : ∀ u, (c u).natAbs ≤ B) (ha : ∀ i ≤ D, K.choose i ≤ A)
    {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) :
    (binValue c x y).natAbs ≤ (D + 1) ^ 2 * (B * A * A) := by
  have hh (u : Box D) :
      (c u * (x.choose u.1.val : ℤ) * (y.choose u.2.val : ℤ)).natAbs ≤ B * A * A := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hc u)
      ((Nat.choose_le_choose _ hx).trans (ha _ (by omega))))
      ((Nat.choose_le_choose _ hy).trans (ha _ (by omega)))
  unfold binValue
  apply (Int.natAbs_sum_le _ _).trans
  have ht := sum_le_card_nsmul univ _ _ (fun u _ ↦ hh u)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,sq] using ht

/-- 起点处为零且网格上足够小时，每个大格同时为零。 -/
theorem binValue_heavy {D k m n H h B A : ℕ} {c : Box D → ℤ} (hd : D ≤ H)
    (hc : ∀ u, (c u).natAbs ≤ B) (ha : ∀ i ≤ D, k.choose i ≤ A)
    (hs : ((D + 1) ^ 2 * (B * A * A)) ^ h ≤ m)
    (hz : binValue c (k + m) (k + n) = 0) :
    ∀ z ∈ heavy m n k H h, binValue c (k - z.1) (k - z.2) = 0 := by
  intro z hmem
  obtain ⟨hg,hu⟩ := mem_filter.mp hmem
  have hh := (binValue_mod (m := m) (n := n) c hd hg).symm
  rw [hz,Int.modEq_zero_iff_dvd] at hh
  have he : packet m n H z ∣ (binValue c (k - z.1) (k - z.2)).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  by_contra hne
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) he
  exact hu.not_ge ((Nat.pow_le_pow_left (hl.trans
    (binValue_bound hc ha (Nat.sub_le _ _) (Nat.sub_le _ _))) _).trans hs)

/-- 在一个点施加一个方程。系数盒只要大于可能的非负取值数即可。 -/
theorem binomial_pigeonhole {D B K A x y : ℕ} (hx : x ≤ K) (hy : y ≤ K)
    (ha : ∀ i ≤ D, K.choose i ≤ A)
    (hbox : (D + 1) ^ 2 * (B * A * A) + 1 < (B + 1) ^ ((D + 1) ^ 2)) :
    ∃ c : Box D → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ B) ∧ binValue c x y = 0 := by
  let lift (c : Box D → Fin (B + 1)) (u : Box D) : ℤ := (c u).val
  have pos (c : Box D → Fin (B + 1)) : 0 ≤ binValue (lift c) x y := by
    apply sum_nonneg
    intro u _
    unfold lift
    positivity
  have bound (c : Box D → Fin (B + 1)) :
      (binValue (lift c) x y).natAbs ≤ (D + 1) ^ 2 * (B * A * A) := by
    exact binValue_bound (fun u ↦ by simpa [lift] using Nat.le_of_lt_succ (c u).isLt)
      ha hx hy
  let f (c : Box D → Fin (B + 1)) : Fin ((D + 1) ^ 2 * (B * A * A) + 1) :=
    ⟨_,Nat.lt_succ_of_le (bound c)⟩
  have hc : Fintype.card (Fin ((D + 1) ^ 2 * (B * A * A) + 1)) <
      Fintype.card (Box D → Fin (B + 1)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,sq] using hbox
  obtain ⟨c,d,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun u ↦ lift c u - lift d u,?_,?_,?_⟩
  · intro h
    apply hne
    funext u
    have hu := congrFun h u
    simp only [lift, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at hu
    exact Fin.ext hu
  · intro u
    have h₁ := (c u).isLt
    have h₂ := (d u).isLt
    change (lift c u - lift d u).natAbs ≤ B
    unfold lift
    omega
  · have h := congrArg Fin.val he
    change (binValue (lift c) x y).natAbs = (binValue (lift d) x y).natAbs at h
    have h₁ := pos c
    have h₂ := pos d
    simp only [binValue, sub_mul, sum_sub_distrib]
    change binValue (lift c) x y - binValue (lift d) x y = 0
    omega

/-- 给出端点和网格上的二项式上界后，无需预设大格的数目。 -/
theorem binomial_heavy_curve {D k m n H h B A R : ℕ} (hd : D ≤ H) (hn : n ≤ m)
    (hr : ∀ i ≤ D, (k + m).choose i ≤ R)
    (ha : ∀ i ≤ D, k.choose i ≤ A)
    (hbox : (D + 1) ^ 2 * (B * R * R) + 1 < (B + 1) ^ ((D + 1) ^ 2))
    (hs : ((D + 1) ^ 2 * (B * A * A)) ^ h ≤ m) :
    ∃ c : Box D → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ B) ∧
      binValue c (k + m) (k + n) = 0 ∧
      ∀ z ∈ heavy m n k H h, binValue c (k - z.1) (k - z.2) = 0 := by
  obtain ⟨c,hne,hc,hz⟩ := binomial_pigeonhole le_rfl (Nat.add_le_add_left hn k) hr hbox
  exact ⟨c,hne,hc,hz,binValue_heavy hd hc ha hs hz⟩

/-- 二项式基的三角性排除了系数非零却处处为零的情形。 -/
theorem binValue_nonzero {D : ℕ} {c : Box D → ℤ} (hc : c ≠ 0) :
    ∃ x ≤ D, ∃ y ≤ D, binValue c x y ≠ 0 := by
  let S := univ.filter fun u : Box D ↦ c u ≠ 0
  have hn : S.Nonempty := by
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hc
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image S (fun u ↦ u.1.val + u.2.val) hn
  refine ⟨u.1.val,by omega,u.2.val,by omega,?_⟩
  unfold binValue
  rw [sum_eq_single u]
  · simpa using (mem_filter.mp hu).2
  · intro v hv hne
    by_cases h : c v = 0
    · simp [h]
    have hle := hmin v (mem_filter.mpr ⟨hv,h⟩)
    by_cases hx : u.1.val < v.1.val
    · simp [Nat.choose_eq_zero_of_lt hx]
    have hy : u.2.val < v.2.val := by
      by_contra hy
      exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    simp [Nat.choose_eq_zero_of_lt hy]
  · simp

end Erdos677.Packets
