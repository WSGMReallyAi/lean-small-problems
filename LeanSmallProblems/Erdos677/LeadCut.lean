module

public import LeanSmallProblems.Erdos677.LeadLift

/-!
# 一次行列分割的过点式

格子模数 q 与该格以外的局部因子互素。在实际点消去两项的公共因子，
不会损失模 q 的本原方向读数。此处各余因子及其符号都允许任意指定。
-/

@[expose] public section
namespace Erdos677.LeadCut

variable {q x y r s R S d c f a b : ℤ}

lemma cancel (h : q.gcd d = 1) : q ∣ d * x ↔ q ∣ x := by
  rw [mul_comm]
  exact ⟨fun hd => Int.dvd_of_dvd_mul_left_of_gcd_one hd h,fun hd => dvd_mul_of_dvd_left hd _⟩

lemma unit (h : q.gcd r = 1) (g : q.gcd s = 1) : q.gcd (r * s) = 1 := by
  rw [Int.gcd_eq_natAbs,Int.natAbs_mul]
  rw [Int.gcd_eq_natAbs] at h g
  exact Nat.Coprime.mul_right h g

lemma transfer (h : q ∣ r - R) (g : q.gcd r = 1) : q.gcd R = 1 := by
  have hd := Int.gcd_dvd_left q R
  have ht : (q.gcd R : ℤ) ∣ r := by
    simpa only [sub_add_cancel] using dvd_add (hd.trans h) (Int.gcd_dvd_right q R)
  exact Nat.eq_one_of_dvd_one (g ▸ Int.dvd_gcd hd ht)

lemma primitive (h : x.gcd y = 1) (hr : q.gcd r = 1) (hs : q.gcd s = 1)
    (hx : d * c = x * r) (hy : d * f = y * s) : q.gcd d = 1 := by
  obtain ⟨i,j,he⟩ := LeadLift.linear.mp (show (x.gcd y : ℤ) ∣ (1 : ℤ) by simp [h])
  have hd : d ∣ r * s := by
    refine ⟨i * c * s + j * f * r,?_⟩
    linear_combination r * s * he - i * s * hx - j * r * hy
  have hm := Int.dvd_gcd (Int.gcd_dvd_left q d) ((Int.gcd_dvd_right q d).trans hd)
  rw [unit hr hs] at hm
  exact Nat.eq_one_of_dvd_one hm

/-- 对应两个交叉乘积，消去整行公因数后，两边首阶判据等价。 -/
theorem read (h : x.gcd y = 1) (hr : q.gcd r = 1) (hs : q.gcd s = 1)
    (hx : d * c = x * r) (hy : d * f = y * s) (hu : q ∣ r - R) (hv : q ∣ s - S) :
    q ∣ b * R * f - a * S * c ↔ q ∣ b * y - a * x := by
  have hd := primitive h hr hs hx hy
  have ht := unit (transfer hu hr) (transfer hv hs)
  have hu' := dvd_mul_of_dvd_right hu (-a * S * x)
  have hv' := dvd_mul_of_dvd_right hv (b * R * y)
  have he : q ∣ d * (b * R * f - a * S * c) - R * S * (b * y - a * x) := by
    convert dvd_add hu' hv' using 1
    ring_nf
    linear_combination b * R * hy - a * S * hx
  rw [← cancel hd,← cancel (x := b * y - a * x) ht]
  exact ⟨fun ha => (dvd_sub_right ha).mp he,fun hb => (dvd_sub_left hb).mp he⟩

open Polynomial Finset

/-- 两个非零式共同覆盖方格，两个变量的同一次数上限至少为格宽的一半。 -/
theorem cover {K : Type*} [CommRing K] [IsDomain K] {T : Finset K}
    {F G : Polynomial K[X]} {d : ℕ} (hf : F ≠ 0) (hg : G ≠ 0)
    (hu : F.natDegree ≤ d) (hv : G.natDegree ≤ d)
    (hf' : ∀ i, (F.coeff i).natDegree ≤ d) (hg' : ∀ i, (G.coeff i).natDegree ≤ d)
    (hz : ∀ u ∈ T, ∀ v ∈ T, (F.map (evalRingHom u)).eval v *
      (G.map (evalRingHom u)).eval v = 0) : (T.card + 1) / 2 ≤ d := by
  by_contra! h
  have hd : d + d < T.card := by omega
  have he (u) (h : u ∈ T) : F.map (evalRingHom u) * G.map (evalRingHom u) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _
      (natDegree_mul_le.trans_lt ((Nat.add_le_add (natDegree_map_le.trans hu)
        (natDegree_map_le.trans hv)).trans_lt hd))
    intro v hv
    rw [eval_mul]
    exact hz u h v hv
  have hn : F.coeff F.natDegree * G.coeff G.natDegree = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _
      (natDegree_mul_le.trans_lt ((Nat.add_le_add (hf' _) (hg' _)).trans_lt hd))
    intro u hu
    rw [eval_mul]
    rcases mul_eq_zero.mp (he u hu) with h | h
    · have h₁ := congrArg (fun P : K[X] => P.coeff F.natDegree) h
      simp only [coeff_map,coeff_zero] at h₁
      exact mul_eq_zero_of_left h₁ _
    · have h₁ := congrArg (fun P : K[X] => P.coeff G.natDegree) h
      simp only [coeff_map,coeff_zero] at h₁
      exact mul_eq_zero_of_right _ h₁
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg) hn

end Erdos677.LeadCut
