module

public import LeanSmallProblems.Erdos677.ReadScale
public import LeanSmallProblems.Erdos677.ReadJoint

/-!
# 任意删项得到的公因数怎样精确校正
-/

@[expose] public section
namespace Erdos677.ReadMix
open Finset ReadScale ReadLocal ReadMass ReadBlock

def extra (n t : ℕ) (S : Finset ℕ) := ((range (n + 1)) \ S).gcd (weight n t)

variable {n t x y : ℕ} {S : Finset ℕ}

theorem split (ht : n < t) (hs : S ⊆ range (n + 1)) :
    off n t S = mass n t S * extra n t S := by
  let T := range (n+1) \ S
  have hu : T ⊆ range (n+1) := sdiff_subset
  have hd (i) (hi : i ∈ T) : off n t S ∣ mag n t i := gcd_dvd hi
  have hh (i) (hi : i ∈ T) := Nat.le_of_lt_succ (mem_range.mp (hu hi))
  have hc : (off n t S).Coprime (mass n t T) := by
    rw [ReadHalf.prod ht hu,Nat.coprime_prod_right_iff]
    exact fun i hi => Nat.Coprime.of_dvd_left (hd i hi) (ReadScale.unit ht (hh i hi)).symm
  have he (i) (hi : i ∈ T) :
      mass n t T * (mass n t S * weight n t i) = mag n t i * part n t i := by
    rw [← mul_assoc,mul_comm (mass n t T),ReadHalf.div ht hs,scaled ht (hh i hi)]
  have hq : T.gcd (fun i => mass n t S * weight n t i) = mass n t S * extra n t S := by
    simp only [Finset.gcd_mul_left,normalize_eq,extra,T]
  rw [← hq]
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun i hi => hc.dvd_of_dvd_mul_left ?_
    rw [he i hi]
    exact dvd_mul_of_dvd_left (hd i hi) _
  refine Finset.dvd_gcd fun i hi => (gcd_dvd hi).trans ?_
  apply Nat.dvd_of_mul_dvd_mul_left (ReadMass.positive ht (hh i hi))
  change part n t i * (mass n t S * weight n t i) ∣ part n t i * mag n t i
  rw [mul_comm (part n t i) (mag n t i),← he i hi]
  exact Nat.mul_dvd_mul_right (dvd_lcm hi) _

lemma periodic (he : x ≡ y [MOD Nat.lcmUpto n]) (S : Finset ℕ) :
    extra n (x+n+1) S = extra n (y+n+1) S := by
  refine Finset.gcd_congr rfl fun i hi => ?_
  exact ReadScale.periodic (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1)) he

theorem correct (ht : n < t) (hs : S ⊆ range (n + 1)) (hh : S ≠ range (n + 1)) :
    off n t S / extra n t S = mass n t S := by
  have hx : 0 < extra n t S := by
    obtain ⟨i,hi,h⟩ := Set.not_subset.mp (show ¬ (range (n+1) : Set ℕ) ⊆ S from
      fun h' => hh (Subset.antisymm hs h'))
    exact Nat.pos_of_dvd_of_pos (gcd_dvd (mem_sdiff.mpr ⟨hi,h⟩))
      (ReadScale.positive ht (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [split ht hs,Nat.mul_div_cancel _ hx]

end Erdos677.ReadMix
