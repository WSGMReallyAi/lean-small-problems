module

public import LeanSmallProblems.Erdos677.AnchorPair

/-!
# 任意有限辅助式族的共同整除

每个结式约去同一个带重数的格点因子。若剩余因子有一个消去投影坐标的
线性组合，便用这个组合控制全部取值的公因数。不要求任意两条足够。
-/

@[expose] public section
namespace Erdos677.AnchorFamily
open Polynomial Finset Packets AnchorContent AnchorProjection AnchorDivision AnchorPair
open scoped Polynomial.Bivariate
variable {ι : Type*} {T : Finset ι} {p : ι → ℤ} {D : ℤ[X]} {E V : ι → ℤ[X][Y]}
  {S : Finset (ℕ × ℕ)} {r : ℕ × ℕ → ℕ} {m n k : ℕ}

theorem certificate
    (hv : ∀ i ∈ T, C (p i) ∣ (E i * block S r).eval (line m n))
    (he : ∑ i ∈ T, V i * E i = C D) :
    T.gcd (fun i ↦ (p i).natAbs) ∣ size D * ∏ z ∈ S, cell m n z ^ r z := by
  suffices h : T.gcd (fun i ↦ (p i).natAbs) ∣ size ((C D * block S r).eval (line m n)) by
    simp only [eval_mul,eval_C,specialize,map_mul,map_prod,map_pow,size_line] at h
    exact h
  rw [dvd_size,← he,Finset.sum_mul,eval_finsetSum]
  apply Finset.dvd_sum
  intro i hi
  rw [mul_assoc,eval_mul]
  have hg := Finset.gcd_dvd (f := fun i ↦ (p i).natAbs) hi
  exact dvd_mul_of_dvd_right ((map_dvd C (Int.dvd_natAbs.mp
    (Int.natCast_dvd_natCast.mpr hg))).trans (hv i hi)) _

theorem common_value (hs : S ⊆ grid k)
    (hl : ∀ i ∈ T, ∀ z ∈ S, packet m n k z ^ r z ∣ (p i).natAbs)
    (hv : ∀ i ∈ T, C (p i) ∣ (E i * block S r).eval (line m n))
    (he : ∑ i ∈ T, V i * E i = C D) :
    ∃ w : ℕ, T.gcd (fun i ↦ (p i).natAbs) = (∏ z ∈ S, packet m n k z ^ r z) * w ∧
      w ∣ size D * Nat.lcmUpto k ^ (∑ z ∈ S, r z) := by
  have hh : (∏ z ∈ S, packet m n k z ^ r z) ∣ T.gcd (fun i ↦ (p i).natAbs) := by
    apply Finset.dvd_gcd
    intro i hi
    simpa using lower le_rfl hs (hl i hi) (hl i hi)
  obtain ⟨w,hw⟩ := hh
  refine ⟨w,hw,?_⟩
  have hp : 0 < ∏ z ∈ S, packet m n k z ^ r z :=
    prod_pos (fun z hz ↦ pow_pos (packet_pos m n k (hs hz)) _)
  have hu := (certificate hv he).trans (Nat.mul_dvd_mul_left _ (cost m n k S r))
  rw [hw,← mul_assoc,mul_comm _ (∏ z ∈ S, packet m n k z ^ r z)] at hu
  exact Nat.dvd_of_mul_dvd_mul_left hp hu

theorem on_curve {P : ℤ[X][Y]} {F : ι → ℤ[X][Y]} {a : ℕ} {d : ι → ℕ}
    (hp : bound a P) (ha : a ≠ 0) (hf : ∀ i ∈ T, bound (d i) (F i))
    (hx : P.evalEval (m : ℤ) (n : ℤ) = 0) (hs : S ⊆ grid k)
    (hl : ∀ i ∈ T, ∀ z ∈ S, packet m n k z ^ r z ∣
      ((F i).evalEval (m : ℤ) (n : ℤ)).natAbs)
    (hr : ∀ i ∈ T, elim P (F i) a (d i) = E i * block S r)
    (he : ∑ i ∈ T, V i * E i = C D) :
    ∃ w : ℕ, T.gcd (fun i ↦ ((F i).evalEval (m : ℤ) (n : ℤ)).natAbs) =
      (∏ z ∈ S, packet m n k z ^ r z) * w ∧
      w ∣ size D * Nat.lcmUpto k ^ (∑ z ∈ S, r z) := by
  refine common_value hs hl ?_ he
  intro i hi
  obtain ⟨A,B,hh⟩ := at_point hp (hf i hi) (Or.inl ha) m n
  rw [hx,map_zero,zero_mul,zero_add,hr i hi] at hh
  exact ⟨B,hh.symm⟩

end Erdos677.AnchorFamily
