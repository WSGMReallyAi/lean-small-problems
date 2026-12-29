module

public import LeanSmallProblems.Erdos677.SyncClear

/-!
# 共同平移的总积比何时能确定全部位置

只用可验证的两点偏差整除、严格次序和末项高度。
-/

@[expose] public section
namespace Erdos677.SyncTotal
open Finset SyncPair SyncClear

def side (S : Finset ℕ) (d : ℕ) (X Z : ℕ → ℕ) :=
  ∏ i ∈ S, (X i + d) * Z i

def row (x i : ℕ) := x + i

variable {S : Finset ℕ} {X Z : ℕ → ℕ} {x d n i j : ℕ}

lemma decrease (hd : 0 < d) (hx : ∀ i ∈ S, 0 < X i) (hz : ∀ i ∈ S, 0 < Z i)
    (hle : ∀ i ∈ S, Z i ≤ X i) (hlt : ∃ i ∈ S, Z i < X i) :
    side S d X Z < side S d Z X := by
  apply prod_lt_prod₀ (fun i hi => Nat.mul_pos (Nat.add_pos_left (hx i hi) d) (hz i hi))
  · intro i hi
    nlinarith only [Nat.mul_le_mul_left d (hle i hi)]
  · obtain ⟨i,hi,he⟩ := hlt
    exact ⟨i,hi,by nlinarith only [Nat.mul_lt_mul_of_pos_left he hd]⟩

lemma capacity (hd : 0 < d) (hs : separated S Z X d)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (ha : Z i ≠ X i) (hb : Z j ≠ X j) :
    mass (Z i) d * mass (Z j) d ≤ d * d * (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j)) := by
  apply Nat.le_of_dvd _ (hs i hi j hj hne)
  exact Nat.mul_pos (Nat.mul_pos hd hd)
    (Nat.mul_pos (by unfold Nat.dist; omega) (by unfold Nat.dist; omega))

lemma above (h : X i < Z i) : d * Nat.dist (Z i) (X i) < mass (Z i) d := by
  rw [Nat.dist_eq_sub_of_le_right h.le,mass]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    (by nlinarith [Nat.mul_pos (show 0 < Z i by omega) (show 0 < Z i by omega)])

theorem unique (hd : 0 < d) (hs : separated S Z X d)
    (hi : i ∈ S) (hj : j ∈ S) (ha : X i < Z i) (hb : X j < Z j) : i = j := by
  by_contra h
  have ht := capacity hd hs hi hj h ha.ne' hb.ne'
  rw [mul_mul_mul_comm] at ht
  exact (Nat.mul_lt_mul_of_lt_of_lt (above ha) (above hb)).not_ge ht

lemma beforeLast (hd : 0 < d) (hs : separated (range (n + 1)) Z (row x) d)
    (ho : ∀ i < n, Z i < Z (i + 1)) (hi : i < n) : Z i ≤ row x i := by
  by_contra! h
  have hj : row x (i + 1) < Z (i + 1) := by
    have := ho i hi
    unfold row at *
    omega
  exact (Nat.ne_of_lt (Nat.lt_succ_self _))
    (unique hd hs (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) h hj)

lemma merge (hx : ∀ i ∈ S, 0 < X i) (hz : ∀ i ∈ S, 0 < Z i)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (h : (X i + d) * (X j + d) * (Z i * Z j) < (Z i + d) * (Z j + d) * (X i * X j))
    (he : ∀ l ∈ S, l ≠ j → Z l ≤ X l) :
    side S d X Z < side S d Z X := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hs : (S.erase i).erase j ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have split (a : ℕ → ℕ) :
      ∏ l ∈ S, a l = a i * a j * ∏ l ∈ (S.erase i).erase j, a l := by
    rw [mul_assoc,mul_prod_erase _ _ hj',mul_prod_erase _ _ hi]
  rw [side,side,split,split (fun l => (Z l + d) * X l)]
  rw [mul_mul_mul_comm (X i + d),mul_mul_mul_comm (Z i + d)] at h
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h
    (prod_pos (fun l hl => Nat.mul_pos (Nat.add_pos_left (hx l (hs hl)) d) (hz l (hs hl))))) ?_
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro l hl
  nlinarith only [Nat.mul_le_mul_left d (he l (hs hl) (mem_erase.mp hl).1)]

theorem gain (hx : 0 < x) (hd : 0 < d)
    (hz : ∀ i ∈ range (n + 1), 0 < Z i)
    (hs : separated (range (n + 1)) Z (row x) d)
    (ho : ∀ i < n, Z i < Z (i + 1)) (hl : d * d < 4 * mass (x + n) d)
    (h : ∃ i ∈ range (n + 1), Z i < row x i) :
    side (range (n + 1)) d (row x) Z < side (range (n + 1)) d Z (row x) := by
  have hp (i) (_ : i ∈ range (n + 1)) : 0 < row x i := Nat.add_pos_left hx i
  have he (i) (hi : i ∈ range (n + 1)) (hne : i ≠ n) : Z i ≤ row x i :=
    beforeLast hd hs ho (by have := mem_range.mp hi; omega)
  by_cases hh : Z n ≤ row x n
  · apply decrease hd hp hz _ h
    intro i hi
    by_cases hi' : i = n
    · exact hi' ▸ hh
    · exact he i hi hi'
  obtain ⟨i,hi,hi'⟩ := h
  have hj := mem_range.mpr (Nat.lt_succ_self n)
  have hh' : row x n < Z n := by omega
  have hn : i ≠ n := by rintro rfl; omega
  have hc := capacity hd hs hi hj hn hi'.ne hh'.ne'
  rw [Nat.dist_eq_sub_of_le hi'.le,Nat.dist_eq_sub_of_le_right hh'.le] at hc
  have hu : row x i ≤ row x n := Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hi)) x
  exact merge hp hz hi hj hn (strict hd hu hi' hh' hl hc) he

theorem rigid (hx : 0 < x) (hd : 0 < d)
    (hz : ∀ i ∈ range (n + 1), 0 < Z i)
    (hs : separated (range (n + 1)) Z (row x) d)
    (ho : ∀ i < n, Z i < Z (i + 1)) (hl : d * d < 4 * mass (x + n) d) :
    side (range (n + 1)) d (row x) Z = side (range (n + 1)) d Z (row x) ↔
      ∀ i ≤ n, Z i = x + i := by
  constructor
  · intro h
    have he (i) (hi : i ∈ range (n + 1)) : row x i ≤ Z i := by
      by_contra! hv
      exact (gain hx hd hz hs ho hl ⟨i,hi,hv⟩).ne h
    intro i hi
    have hi' := mem_range.mpr (Nat.lt_succ_of_le hi)
    refine Nat.le_antisymm ?_ (he i hi')
    by_contra! hv
    exact (decrease hd hz (fun i _ => Nat.add_pos_left hx i) he ⟨i,hi',hv⟩).ne h.symm
  · intro h
    refine prod_congr rfl fun i hi => ?_
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]
    rfl

end Erdos677.SyncTotal
