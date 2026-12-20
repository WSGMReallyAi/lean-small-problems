module

public import LeanSmallProblems.Erdos677Neighbors

/-!
# Erdős 677 同一格的所有整数线性式

把成员对和带符号的二项式系数对分别约分。任意线性式与互素因子的
最大公因数都能精确传递。取和与差时，还能把成员对换成正反窗口的商。
-/

@[expose] public section
namespace Erdos677.Lift
open Finset Packets Overlap Diagonal

private lemma transport {x y a b N c d : ℤ} (h : IsCoprime x y)
    (he : a * x ≡ b * y [ZMOD N]) (hd : N ∣ c * x + d * y) :
    N ∣ c * b + d * a := by
  obtain ⟨r,s,hrs⟩ := h
  have hx : N ∣ x * (c * b + d * a) := by
    convert dvd_add (dvd_mul_of_dvd_left hd b) (dvd_mul_of_dvd_left he.symm.dvd d) using 1
    ring
  have hy : N ∣ y * (c * b + d * a) := by
    convert dvd_add (dvd_mul_of_dvd_left hd a) (dvd_mul_of_dvd_left he.dvd c) using 1
    ring
  convert dvd_add (dvd_mul_of_dvd_left hx r) (dvd_mul_of_dvd_left hy s) using 1
  linear_combination -(c * b + d * a) * hrs

theorem forms_eq {x y a b : ℤ} {u : ℕ} (h : IsCoprime x y) (h' : IsCoprime a b)
    (he : a * x ≡ b * y [ZMOD (u : ℤ)]) (c d : ℤ) :
    u.gcd (c * x + d * y).natAbs = u.gcd (c * b + d * a).natAbs := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    apply Int.natCast_dvd.mp
    exact transport h (he.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    apply Int.natCast_dvd.mp
    have he' : y * b ≡ x * a [ZMOD (u : ℤ)] := by rw [mul_comm y,mul_comm x]; exact he.symm
    exact transport h'.symm (he'.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))

def first (k A j : ℕ) : ℤ := (A : ℤ) * coeff k j

theorem primitive {m n k i j A B : ℕ} (hi : i < k) (hj : j < k)
    (hA : 0 < A) (he : prodI m k * A = prodI n k * B) :
    let x := m + i + 1
    let y := n + j + 1
    let g := x.gcd y
    let u := g / g.gcd (Nat.lcmUpto k)
    let r := (first k A j).gcd (first k B i)
    let a := first k A j / (r : ℤ)
    let b := first k B i / (r : ℤ)
    IsCoprime a b ∧ a * ↑(x / g) ≡ b * ↑(y / g) [ZMOD (u : ℤ)] := by
  let x := m + i + 1
  let y := n + j + 1
  let g := x.gcd y
  let u := g / g.gcd (Nat.lcmUpto k)
  let r := (first k A j).gcd (first k B i)
  let a := first k A j / (r : ℤ)
  let b := first k B i / (r : ℤ)
  have hr : 0 < r := by
    unfold r
    rw [Int.gcd_eq_natAbs]
    apply Nat.gcd_pos_of_pos_left
    apply Int.natAbs_pos.mpr
    unfold first coeff
    have := Nat.choose_pos (show j ≤ k - 1 by omega)
    exact mul_ne_zero (by positivity) (mul_ne_zero (by simp) (by positivity))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold x; omega)
  refine ⟨Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hr),?_⟩
  have hx : g ∣ x := Nat.gcd_dvd_left _ _
  have hy : g ∣ y := Nat.gcd_dvd_right _ _
  obtain ⟨v,hv,hv'⟩ := member_unit hi hx
  obtain ⟨w,hw,hw'⟩ := member_unit hj hy
  have h : first k A j * ((x : ℤ) * v) = first k B i * ((y : ℤ) * w) := by
    rw [← hv,← hw]
    unfold first
    linear_combination coeff k i * coeff k j * ratio he
  have hh : a * ↑(x / g) * v = b * ↑(y / g) * w := by
    apply mul_left_cancel₀ (show (r : ℤ) * g ≠ 0 by positivity)
    have ha : (r : ℤ) * a = first k A j := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    have hb : (r : ℤ) * b = first k B i := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
    have h₁ : (g : ℤ) * ↑(x / g) = x := by exact_mod_cast Nat.mul_div_cancel' hx
    have h₂ : (g : ℤ) * ↑(y / g) = y := by exact_mod_cast Nat.mul_div_cancel' hy
    rw [show (r : ℤ) * g * (a * ↑(x / g) * v) = (r * a) * (g * ↑(x / g) * v) by ring,
      show (r : ℤ) * g * (b * ↑(y / g) * w) = (r * b) * (g * ↑(y / g) * w) by ring,
      ha,hb,h₁,h₂,h]
  have h₁ := hv'.mul_left (a * ↑(x / g))
  have h₂ := hw'.mul_left (b * ↑(y / g))
  rw [mul_one,hh] at h₁
  rw [mul_one] at h₂
  exact h₁.symm.trans h₂

/-- 一个成员已经含有超过 L 中重数的素因子时，窗口中其他成员
不能再为这个素数提高共同因子的重数。 -/
theorem window_coprime {k D b l y : ℕ} (hl : l ≤ k) (hy : y ∈ Ioc b (b + l)) :
    let g := D.gcd y
    (g / g.gcd (Nat.lcmUpto k)).Coprime (common D b l / g) := by
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  let g := D.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hG : g ∣ common D b l := Nat.gcd_dvd_gcd_of_dvd_right D (dvd_lcmInterval hy₁ hy₂)
  apply Nat.coprime_of_dvd
  intro p hp hu hc
  let f := g.factorization p
  have hf : p ^ f ∣ g := Nat.ordProj_dvd _ _
  have hn : ¬ p ^ (f + 1) ∣ g := by
    rw [hp.pow_dvd_iff_le_factorization hg.ne']
    exact Nat.not_succ_le_self _
  have hlarge : k < p ^ f := by
    by_contra! h
    have ht : p ^ f ∣ Nat.lcmUpto k := by
      rw [← lcmInterval_zero_eq_lcmUpto]
      exact dvd_lcmInterval (pow_pos hp.pos _) (by omega)
    apply hn
    rw [pow_succ]
    exact (Nat.mul_dvd_mul (Nat.dvd_gcd hf ht) hu).trans
      (dvd_of_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)))
  have hh : p ^ (f + 1) ∣ common D b l := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hf hc).trans (dvd_of_eq (Nat.mul_div_cancel' hG))
  obtain ⟨z,hz,ht⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.succ_pos f)
    (hh.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
  have hy' : p ^ f ∣ y := hf.trans (Nat.gcd_dvd_right _ _)
  have hz' := (Nat.pow_dvd_pow p (Nat.le_succ f)).trans ht
  rcases lt_trichotomy y z with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < z - y) (Nat.dvd_sub hz' hy')
    omega
  · subst z
    exact hn (Nat.dvd_gcd (hh.trans (Nat.gcd_dvd_left _ _)) ht)
  · have := Nat.le_of_dvd (by omega : 0 < y - z) (Nat.dvd_sub hy' hz')
    omega

theorem window_eq {k D b l y : ℕ} (hl : l ≤ k) (hy : y ∈ Ioc b (b + l)) :
    let g := D.gcd y
    let u := g / g.gcd (Nat.lcmUpto k)
    u.gcd (residual D b l) = u.gcd (D / g) := by
  let g := D.gcd y
  let G := common D b l
  have hc := window_coprime (D := D) hl hy
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hG : g ∣ G := Nat.gcd_dvd_gcd_of_dvd_right D (dvd_lcmInterval hy₁ hy₂)
  have he : D / g = G / g * residual D b l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← mul_assoc,Nat.mul_div_cancel' hG,factor]
  dsimp only
  rw [he,Nat.gcd_comm _ (_ * _),hc.symm.gcd_mul_left_cancel,Nat.gcd_comm]

private lemma slope_gcd (x y : ℕ) (t : ℤ) :
    ((x : ℤ) + t * y).natAbs.gcd y = x.gcd y := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    apply Int.natCast_dvd_natCast.mp
    exact (dvd_add_left (dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) t)).mp
        (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mp (dvd_add (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) t))

/-- 对任意整数 t 和任何包含 y 的长度至多 k 的窗口同时成立。
t = -1 给出正向商，t = 1 给出反向商。 -/
theorem slope {m n k i j A B z l : ℕ} (hi : i < k) (hj : j < k)
    (hA : 0 < A) (he : prodI m k * A = prodI n k * B)
    (hl : l ≤ k) (hy : n + j + 1 ∈ Ioc z (z + l)) (t : ℤ) :
    let x := m + i + 1
    let y := n + j + 1
    let g := x.gcd y
    let u := g / g.gcd (Nat.lcmUpto k)
    let r := (first k A j).gcd (first k B i)
    let a := first k A j / (r : ℤ)
    let b := first k B i / (r : ℤ)
    u.gcd (residual ((x : ℤ) + t * y).natAbs z l) = u.gcd (b + t * a).natAbs := by
  let x := m + i + 1
  let y := n + j + 1
  let g := x.gcd y
  let D := ((x : ℤ) + t * y).natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold x; omega)
  obtain ⟨hc,hm⟩ := primitive hi hj hA he
  have hf := forms_eq (Nat.coprime_div_gcd_div_gcd hg).isCoprime hc hm 1 t
  rw [one_mul,one_mul] at hf
  have hw := window_eq (D := D) hl hy
  dsimp only at hw ⊢
  have hgd : D.gcd y = g := slope_gcd x y t
  rw [hgd] at hw
  have hd : D / g = (↑(x / g) + t * ↑(y / g) : ℤ).natAbs := by
    apply Nat.eq_of_mul_eq_mul_left hg
    have hdiv : g ∣ D := hgd ▸ Nat.gcd_dvd_left D y
    rw [Nat.mul_div_cancel' hdiv]
    have hx : (g : ℤ) * ↑(x / g) = x := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hy' : (g : ℤ) * ↑(y / g) = y := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have ht := congrArg Int.natAbs (show (g : ℤ) * (↑(x / g) + t * ↑(y / g)) = x + t * y by
      rw [mul_add,hx,mul_left_comm,hy'])
    rw [Int.natAbs_mul,Int.natAbs_natCast] at ht
    exact ht.symm
  rw [hd] at hw
  exact hw.trans hf

private lemma mass_gcd {m n k : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ grid k) (R : ℕ) :
    (Overlap.mass m n k s).gcd R = ∏ z ∈ s, (packet m n k z).gcd R := by
  apply Nat.dvd_antisymm
  · unfold Overlap.mass
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      rw [prod_insert hz,prod_insert hz,Nat.gcd_comm]
      apply dvd_trans (gcd_mul_dvd_mul_gcd R (packet m n k z) (∏ w ∈ s, packet m n k w))
      change R.gcd (packet m n k z) * R.gcd (∏ w ∈ s, packet m n k w) ∣ _
      rw [Nat.gcd_comm R,Nat.gcd_comm R]
      exact Nat.mul_dvd_mul dvd_rfl ih
  · apply Nat.dvd_gcd (Finset.prod_dvd_prod_of_dvd _ _ (fun _ _ ↦ Nat.gcd_dvd_left _ _))
    apply prod_dvd_of_isRelPrime
    · intro z hz w hw hne
      exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.of_dvd (Nat.gcd_dvd_left _ _)
        (Nat.gcd_dvd_left _ _) (Packets.coprime m n le_rfl (hs hz) (hs hw) hne))
    exact fun _ _ ↦ Nat.gcd_dvd_right _ _

/-- 线上的格子可取任意子集。这里恢复 grid 中从一开始的编号。 -/
def reducedForm (k A B : ℕ) (t : ℤ) (z : ℕ × ℕ) : ℕ :=
  let a := first k A (z.2 - 1)
  let b := first k B (z.1 - 1)
  let r : ℤ := a.gcd b
  (b / r + t * (a / r)).natAbs

theorem line_eq {m n k A B D b l : ℕ} {s : Finset (ℕ × ℕ)} {t : ℤ}
    (hA : 0 < A) (he : prodI m k * A = prodI n k * B) (hl : l ≤ k)
    (hs : s ⊆ grid k) (hy : ∀ z ∈ s, n + z.2 ∈ Ioc b (b + l))
    (hd : ∀ z ∈ s, ((↑(m + z.1) : ℤ) + t * ↑(n + z.2)).natAbs = D) :
    (Overlap.mass m n k s).gcd (residual D b l) =
      ∏ z ∈ s, (packet m n k z).gcd (reducedForm k A B t z) := by
  rw [mass_gcd hs]
  apply prod_congr rfl
  intro z hz
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp (mem_product.mp (hs hz)).1
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp (mem_product.mp (hs hz)).2
  have hx : m + (z.1 - 1) + 1 = m + z.1 := by omega
  have hy' : n + (z.2 - 1) + 1 = n + z.2 := by omega
  have h := slope (by omega : z.1 - 1 < k) (by omega : z.2 - 1 < k)
    hA he hl (by rw [hy']; exact hy z hz) t
  dsimp only at h
  rw [hx,hy',hd z hz] at h
  exact h

end Erdos677.Lift
