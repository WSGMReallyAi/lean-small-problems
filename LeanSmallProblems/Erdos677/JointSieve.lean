module

public import LeanSmallProblems.Erdos677.JointGraph

/-!
# 平移方框中的同余筛

在步长 Q 与模数 p 互素时，每条坐标轴上最多排除一个剩余类。
不要求平移量为正。大于边长的素数可以按第一坐标上的实际因子计数。
-/

@[expose] public section
namespace Erdos677.JointSieve
open Finset
variable {Q S p : ℕ} {a : ℤ}

def hit (Q S p : ℕ) (a : ℤ) :=
  (range S).filter (fun i : ℕ ↦ (p : ℤ) ∣ a + (Q : ℤ) * i)

theorem same (hc : p.Coprime Q) {i j : ℕ}
    (hi : (p : ℤ) ∣ a + (Q : ℤ) * i) (hj : (p : ℤ) ∣ a + (Q : ℤ) * j) :
    i ≡ j [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Nat.cast_mul, Nat.cast_mul]
  simpa only [add_sub_add_left_eq_sub] using dvd_sub hj hi

theorem count (hc : p.Coprime Q) (S : ℕ) (a : ℤ) :
    (hit Q S p a).card ≤ S / p + 1 := by
  rw [← card_range (S / p + 1)]
  apply card_le_card_of_injOn (fun i ↦ i / p)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj h
  have he : i % p = j % p := same hc (mem_filter.mp hi).2 (mem_filter.mp hj).2
  calc
    i = i % p + p * (i / p) := (Nat.mod_add_div _ _).symm
    _ = j := by rw [he, show i / p = j / p from h, Nat.mod_add_div]

theorem single (hc : p.Coprime Q) (hp : S < p) (a : ℤ) :
    (hit Q S p a).card ≤ 1 := by
  simpa [Nat.div_eq_of_lt hp] using count hc S a

def large (S Q : ℕ) (a : ℤ) :=
  (a.natAbs.primeFactors).filter fun p ↦ S < p ∧ p.Coprime Q

theorem large_count {M : ℕ} (hs : 1 < S) (ha : a ≠ 0)
    (hm : a.natAbs ≤ M) (Q : ℕ) : (large S Q a).card ≤ Nat.log S M := by
  have h : ∏ p ∈ large S Q a, p ∣ a.natAbs :=
    (prod_dvd_prod_of_subset _ _ (fun p ↦ p) (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  apply Nat.le_log_of_pow_le hs
  rw [← prod_const]
  exact (prod_le_prod fun _ hp ↦ (mem_filter.mp hp).2.1.le).trans
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h).trans hm)

def badRow (S Q : ℕ) (a b : ℤ) :=
  if a = 0 then range S else (large S Q a).biUnion fun p ↦ hit Q S p b

theorem badRow_count {M : ℕ} (hs : 1 < S) (ha : a ≠ 0)
    (hm : a.natAbs ≤ M) (Q : ℕ) (b : ℤ) : (badRow S Q a b).card ≤ Nat.log S M := by
  rw [badRow, ite_eq_right ha]
  refine (card_biUnion_le_card_mul _ _ 1 ?_).trans ?_
  · intro p hp
    exact single (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1 _
  simpa using large_count hs ha hm Q

theorem badRow_mem (hs : S < p) (hp : p.Prime) (hc : p.Coprime Q) {b : ℤ} {j : ℕ}
    (hj : j < S) (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b + (Q : ℤ) * j) :
    j ∈ badRow S Q a b := by
  rw [badRow]
  split
  · exact mem_range.mpr hj
  next h =>
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨?_,hs,hc⟩, mem_filter.mpr ⟨mem_range.mpr hj,hb⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, by simpa using Int.natAbs_dvd_natAbs.mpr ha,
      Int.natAbs_ne_zero.mpr h⟩

end Erdos677.JointSieve
