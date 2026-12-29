module

public import LeanSmallProblems.Erdos677.SyncSwap

/-!
# 两个位置都改变时，原列的高度、宽度和最大位移

只要求逐项可读，允许完全约分。即使另一列无序，位移过小也无法
在两个位置同时发生。总积相等时由此排除一切非平凡的短程改变。
-/

@[expose] public section
namespace Erdos677.SyncShift
open Finset SyncClear SyncTotal SyncPrice SyncPair

variable {S : Finset ℕ} {Z t X : ℕ → ℕ} {d i j W R : ℕ}

lemma shared (u v d : ℕ) : (u.gcd d) * (v.gcd d) ∣ d * Nat.dist u v := by
  rw [← Nat.gcd_mul_lcm,mul_comm _ (Nat.lcm _ _)]
  refine Nat.mul_dvd_mul (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) ?_
  have ha := (Nat.gcd_dvd_left (u.gcd d) (v.gcd d)).trans (Nat.gcd_dvd_left _ _)
  have hb := (Nat.gcd_dvd_right (u.gcd d) (v.gcd d)).trans (Nat.gcd_dvd_left _ _)
  exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

lemma move (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hi : i ∈ S) (hne : Z i ≠ X i) :
    d * Z i < ((Z i).gcd d * (Z i).gcd d) * Nat.dist (Z i) (X i) := by
  have hu := single (hz i hi) (hr.1 i hi) (hr.2 i hi).1 (hr.2 i hi).2
  rw [← mul_assoc] at hu
  have ht := Nat.gcd_pos_of_pos_right (Z i) hd
  have hp := Nat.mul_pos ht (Nat.pos_of_dvd_of_pos (hr.1 i hi) ht)
  have h := Nat.le_of_dvd
    (Nat.mul_pos hp (show 0 < Nat.dist (Z i) (X i) by unfold Nat.dist; omega)) hu
  have hq : d * Z i < mass (Z i) d := by
    rw [mass,mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left (by have := hz i hi; omega) (hz i hi)
  exact hq.trans_le (h.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht (hr.1 i hi)))))

theorem pair (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hi : i ∈ S) (hj : j ∈ S) (hne : Z i ≠ Z j) (ha : Z i ≠ X i) (hb : Z j ≠ X j) :
    Z i * Z j < (Nat.dist (Z i) (Z j)) ^ 2 *
        (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j)) := by
  have ht := Nat.le_of_dvd
    (Nat.mul_pos hd (show 0 < Nat.dist (Z i) (Z j) by unfold Nat.dist; omega))
    (shared (Z i) (Z j) d)
  have hh := Nat.mul_lt_mul_of_lt_of_lt (move hd hz hr hi ha) (move hd hz hr hj hb)
  rw [mul_mul_mul_comm d,mul_mul_mul_comm _ (Nat.dist _ _),
    mul_mul_mul_comm ((Z i).gcd d)] at hh
  apply Nat.lt_of_mul_lt_mul_left (a := d * d)
  rw [sq,← mul_assoc (d * d) (Nat.dist _ _ * _),mul_mul_mul_comm d d (Nat.dist _ _)]
  exact hh.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht ht))

theorem fixed (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hx : ∀ i ∈ S, 0 < X i) (he : side S d X Z = side S d Z X)
    (hu : Set.InjOn Z S) (hw : ∀ i ∈ S, ∀ j ∈ S, Nat.dist (Z i) (Z j) ≤ W)
    (hm : ∀ i ∈ S, Nat.dist (Z i) (X i) ≤ R) (hh : ∀ i ∈ S, W * R ≤ Z i) :
    ∀ i ∈ S, X i = Z i := by
  intro l hL
  by_contra hn
  obtain ⟨⟨i,hi,ha⟩,⟨j,hj,hb⟩⟩ := SyncSwap.opposite hx hz hd he ⟨l,hL,Ne.symm hn⟩
  have hne : Z i ≠ Z j := fun h => by have := hu hi hj h; subst j; omega
  have ht := pair hd hz hr hi hj hne ha.ne hb.ne'
  have h := hw i hi j hj
  rw [sq] at ht
  have hh' := ht.trans_le (Nat.mul_le_mul (Nat.mul_le_mul h h)
    (Nat.mul_le_mul (hm i hi) (hm j hj)))
  rw [mul_mul_mul_comm W] at hh'
  exact hh'.not_ge (Nat.mul_le_mul (hh i hi) (hh j hj))

theorem interval {x n : ℕ} (hd : 0 < d) (hp : 0 < x)
    (hr : covers (range (n + 1)) (row x) t X d)
    (hx : ∀ i ∈ range (n + 1), x ≤ X i ∧ X i ≤ x + n)
    (he : side (range (n + 1)) d X (row x) = side (range (n + 1)) d (row x) X)
    (hh : n ^ 2 ≤ x) : ∀ i ∈ range (n + 1), X i = x + i := by
  refine fixed (W := n) (R := n) hd (fun _ _ => Nat.add_pos_left hp _) hr
    (fun i hi => hp.trans_le (hx i hi).1) he ?_ ?_ ?_ ?_
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  · intro i hi j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold Nat.dist
    omega
  · intro i hi
    have := mem_range.mp hi
    have := hx i hi
    unfold Nat.dist
    omega
  · intro i hi
    rw [sq] at hh
    exact hh.trans (Nat.le_add_right _ _)

end Erdos677.SyncShift
