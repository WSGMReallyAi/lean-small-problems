module
public import LeanSmallProblems.HomPolynomials.ClusterPins
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Recovering a common block value from a small sample

The alphabet can be arbitrary. The last counting step works over the
union of all opposite classes, avoiding a factor for their number. -/
@[expose] public section
namespace HomMode
open Finset HomCluster

variable {I J K : Type*} [DecidableEq K]

def err (x y : K) : ℕ := if x ≠ y then 1 else 0

theorem triangle (x y z : K) : err x z ≤ err x y + err y z := by
  unfold err
  split_ifs <;> simp_all

theorem symm (x y : K) : err x y = err y x := by
  simp [err,ne_comm]

variable (A : I → J → K)

theorem count (Y : Finset J) (i j : I) :
    ∑ z ∈ Y, err (A i z) (A j z) = ham A Y i j := by
  simp only [err,ham,differences,sum_boole,Nat.cast_id]

/-- One sampled column agrees with a single value in all but r places.
Every other column agrees on all but at most 2r sampled rows. -/
theorem common {X : Finset I} {Y S : Finset J} {r : ℕ}
    (pos : X.Nonempty) (eq : X.card = Y.card) (sub : Y ⊆ S)
    (rows : ∀ i ∈ X, ∀ j ∈ X, ham A Y i j ≤ r)
    (cols : ∀ y ∈ S, ∀ z ∈ S, ham (fun v u => A u v) X y z ≤ r) :
    ∃ c : K, ∀ z ∈ S, ∑ i ∈ X, err (A i z) c ≤ 2 * r := by
  obtain ⟨x,hx⟩ := pos
  have yp := card_pos.mp (eq ▸ (card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)) : 0 < Y.card)
  have sum : ∑ y ∈ Y, ∑ i ∈ X, err (A i y) (A x y) ≤ ∑ _y ∈ Y, r := by
    rw [sum_comm]
    apply le_trans _ (show ∑ _i ∈ X, r ≤ ∑ _y ∈ Y, r by simp [eq])
    exact sum_le_sum fun i hi => (count A Y i x).le.trans (rows i hi x hx)
  obtain ⟨y,hy,t⟩ := exists_le_of_sum_le yp sum
  refine ⟨A x y,fun z hz => ?_⟩
  have d := cols z hz y (sub hy)
  rw [← count] at d
  calc
    _ ≤ ∑ i ∈ X, (err (A i z) (A i y) + err (A i y) (A x y)) :=
      sum_le_sum fun i _ => triangle _ _ _
    _ ≤ 2 * r := by rw [sum_add_distrib,two_mul]; exact Nat.add_le_add d t

/-- The mode is determined by any one of the sampled columns. -/
theorem unique {X : Finset I} {r : ℕ} (large : 4 * r < X.card)
    (f : I → K) {c d : K} (hc : ∑ x ∈ X, err (f x) c ≤ 2 * r)
    (hd : ∑ x ∈ X, err (f x) d ≤ 2 * r) : c = d := by
  by_contra neq
  have h : ∑ _i ∈ X, (1 : ℕ) ≤ ∑ i ∈ X, (err (f i) c + err (f i) d) := by
    apply sum_le_sum
    intro i _
    have t := triangle c (f i) d
    rw [symm c (f i)] at t
    simpa [err,neq] using t
  rw [sum_add_distrib] at h
  simp at h
  omega

/-- All columns can be charged together, even when c varies by block. -/
theorem aggregate {X : Finset I} {S : Finset J} {r : ℕ}
    (large : 4 * r < X.card) (c : J → K)
    (maj : ∀ z ∈ S, ∑ i ∈ X, err (A i z) (c z) ≤ 2 * r)
    (u : I) (rows : ∀ i ∈ X, ham A S u i ≤ r) :
    ∑ z ∈ S, err (A u z) (c z) ≤ 2 * r := by
  have col (z) (hz : z ∈ S) :
      X.card * err (A u z) (c z) ≤ 2 * ∑ i ∈ X, err (A u z) (A i z) := by
    by_cases eq : A u z = c z
    · simp [err,eq]
    have h : ∑ _i ∈ X, (1 : ℕ) ≤
        ∑ i ∈ X, (err (A u z) (A i z) + err (A i z) (c z)) := by
      apply sum_le_sum
      intro i _
      exact (show (1 : ℕ) = err (A u z) (c z) by simp [err,eq]).le.trans (triangle _ _ _)
    rw [sum_add_distrib] at h
    simp at h
    have b := maj z hz
    rw [show err (A u z) (c z) = 1 by simp [err,eq],mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card by omega)
  calc
    _ = ∑ z ∈ S, X.card * err (A u z) (c z) := mul_sum _ _ _
    _ ≤ ∑ z ∈ S, 2 * ∑ i ∈ X, err (A u z) (A i z) := sum_le_sum col
    _ = 2 * ∑ i ∈ X, ∑ z ∈ S, err (A u z) (A i z) := by rw [← mul_sum,sum_comm]
    _ ≤ 2 * ∑ _i ∈ X, r := Nat.mul_le_mul_left _ (sum_le_sum fun i hi =>
      (count A S u i).le.trans (rows i hi))
    _ = X.card * (2 * r) := by simp [Nat.mul_left_comm]

/-- Arbitrary samples of the two classes recover the same value in both
directions. No choice of favorable sample positions is needed. -/
theorem block {X U : Finset I} {Y S : Finset J} {r : ℕ}
    (large : 4 * r < X.card) (eq : X.card = Y.card) (xu : X ⊆ U) (ys : Y ⊆ S)
    (rows : ∀ i ∈ U, ∀ j ∈ U, ham A S i j ≤ r)
    (cols : ∀ y ∈ S, ∀ z ∈ S, ham (fun v u => A u v) U y z ≤ r) :
    ∃ c : K, (∀ z ∈ S, ∑ i ∈ X, err (A i z) c ≤ 2 * r) ∧
      ∀ i ∈ U, ∑ z ∈ Y, err (A i z) c ≤ 2 * r := by
  have near (i) (hi : i ∈ U) (j) (hj : j ∈ X) : ham A Y i j ≤ r :=
    (ham_mono A ys i j).trans (rows i hi j (xu hj))
  have close (y) (hy : y ∈ S) (z) (hz : z ∈ S) :
      ham (fun v u => A u v) X y z ≤ r :=
    (ham_mono (fun v u => A u v) xu y z).trans (cols y hy z hz)
  obtain ⟨c,h⟩ := common A (card_pos.mp (show 0 < X.card by omega)) eq ys
    (fun i hi => near i (xu hi)) close
  exact ⟨c,h,fun i hi => aggregate A large (fun _ => c) (fun z hz => h z (ys hz)) i (near i hi)⟩

/-- The actual number of exceptional coordinates across the entire row.
The same statement on the transpose counts a whole column. -/
theorem support {X : Finset I} {S : Finset J} {r : ℕ}
    (large : 4 * r < X.card) (c : J → K)
    (maj : ∀ z ∈ S, ∑ i ∈ X, err (A i z) (c z) ≤ 2 * r)
    (u : I) (rows : ∀ i ∈ X, ham A S u i ≤ r) :
    (S.filter fun z => A u z ≠ c z).card ≤ 2 * r := by
  simpa only [err,sum_boole,Nat.cast_id] using aggregate A large c maj u rows

end HomMode
