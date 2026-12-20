module

public import LeanSmallProblems.Erdos677.Minor

/-!
# Erdős 677 的交点与整族窗口

窗口在同一格相交时，两个约化商的最大公因数整除方向行列式。
-/

@[expose] public section
namespace Erdos677.Directions
open Finset Diagonal Minor

private theorem lift {x y z l D q : ℕ} {a b : ℤ} (hy : y ∈ Ioc z (z + l))
    (he : D = (a * x + b * y).natAbs) (hq : q ∣ residual D z l) :
    (↑(x.gcd y * q) : ℤ) ∣ a * x + b * y := by
  rw [Int.natCast_dvd,← he]
  have hx := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)
  have hv := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)
  have hg : x.gcd y ∣ D := by
    rw [he]
    exact Int.natCast_dvd.mp (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hv _))
  have ht : x.gcd y ∣ common D z l := Nat.dvd_gcd hg
    ((Nat.gcd_dvd_right _ _).trans (dvd_lcmInterval (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2))
  exact (Nat.mul_dvd_mul ht hq).trans (factor _ _ _).dvd

theorem directions {x y z w l r D S : ℕ} {a b c d : ℤ}
    (hy : y ∈ Ioc z (z + l)) (hy' : y ∈ Ioc w (w + r))
    (he : D = (a * x + b * y).natAbs) (he' : S = (c * x + d * y).natAbs) :
    (residual D z l).gcd (residual S w r) ∣ (a * d - b * c).natAbs := by
  let q := (residual D z l).gcd (residual S w r)
  let g := x.gcd y
  let J := a * d - b * c
  have hu := lift hy he (Nat.gcd_dvd_left _ (residual S w r))
  have hv := lift hy' he' (Nat.gcd_dvd_right (residual D z l) _)
  have h₁ : (↑(g * q) : ℤ) ∣ J * x := by
    convert dvd_sub (dvd_mul_of_dvd_left hu d) (dvd_mul_of_dvd_left hv b) using 1
    unfold J
    ring
  have h₂ : (↑(g * q) : ℤ) ∣ J * y := by
    convert dvd_sub (dvd_mul_of_dvd_left hv a) (dvd_mul_of_dvd_left hu c) using 1
    unfold J
    ring
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h₁ h₂
  have h := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left,mul_comm J.natAbs] at h
  have := (mem_Ioc.mp hy).1
  exact (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right x (by omega : 0 < y))).mp h

theorem intersect {m n k d X i j : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : k ≤ d) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    (gap d n k ((i : ℤ) - j)).gcd
      (sumLine X n k ((i : ℤ) + j - k - 1)) ∣ 2 := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  have h : ((1 : ℤ) * 1 - (-1) * 1).natAbs = 2 := by norm_num
  rw [← h]
  unfold gap sumLine
  split <;> split <;>
    apply directions (x := m + i) (y := n + j) <;>
    simp only [mem_Ioc,one_mul,neg_one_mul] <;> omega

private lemma hit {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) (h : p ^ e ∣ s.lcm f) : ∃ i ∈ s, p ^ e ∣ f i := by
  by_cases hz : s.lcm f = 0
  · obtain ⟨i,hi,hz⟩ := lcm_eq_zero_iff.mp hz
    exact ⟨i,hi,by rw [hz]; exact dvd_zero _⟩
  have h₀ := lcm_ne_zero_iff.mp hz
  rw [hp.pow_dvd_iff_le_factorization hz,Finset.factorization_lcm h₀,
    Finset.le_sup_iff (by simpa using he)] at h
  obtain ⟨i,hi,ht⟩ := h
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (h₀ i hi)).mpr ht⟩

theorem aggregate {ι κ : Type*} {s : Finset ι} {t : Finset κ} {f : ι → ℕ} {g : κ → ℕ}
    {B : ℕ} (h : ∀ i ∈ s, ∀ j ∈ t, (f i).gcd (g j) ∣ B) :
    (s.lcm f).gcd (t.lcm g) ∣ B := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hu⟩ := hit hp (Nat.pos_of_ne_zero he) ha
  obtain ⟨j,hj,hv⟩ := hit hp (Nat.pos_of_ne_zero he) hb
  exact (Nat.dvd_gcd hu hv).trans (h i hi j hj)

theorem families {m n k d X : ℕ} {s t : Finset ℤ} (hm : m = n + d)
    (hx : X = m + n + k + 1) (hd : k ≤ d)
    (h : ∀ δ ∈ s, ∀ ν ∈ t, δ.natAbs + ν.natAbs < k ∧ Even ((k : ℤ) + 1 + δ + ν)) :
    (s.lcm (gap d n k)).gcd (t.lcm (sumLine X n k)) ∣ 2 := by
  apply aggregate
  intro δ hδ ν hν
  obtain ⟨hu,a,ha⟩ := h δ hδ ν hν
  let i := a.toNat
  let j := (a - δ).toNat
  have hi : i ∈ Ioc 0 k := mem_Ioc.mpr (by unfold i; omega)
  have hj : j ∈ Ioc 0 k := mem_Ioc.mpr (by unfold j; omega)
  have hh := intersect hm hx hd hi hj
  rw [show (i : ℤ) - j = δ by unfold i j; omega,
      show (i : ℤ) + j - k - 1 = ν by unfold i j; omega] at hh
  exact hh

end Erdos677.Directions
