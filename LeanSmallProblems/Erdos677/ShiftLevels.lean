module

public import LeanSmallProblems.Erdos677.MirrorTotal
public import LeanSmallProblems.Erdos677.WindowValuation

/-!
# 任意形状的镜像缺额与所有重数层

对每个数去掉与 Q 共有的部分，这个操作与有限最大公因数、最小公倍数
以及全部重数层交换。去掉连续性后，各行缺额相乘时多出的因子有精确公式。
-/

@[expose] public section
namespace Erdos677.ShiftLevels
open Finset MirrorCost RepeatBase WindowValuation

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {f : ι → ℕ} {g : κ → ℕ}
  {Q : ℕ} {D : ι → κ → ℕ}

theorem join (S : Finset ι) (f : ι → ℕ) (hq : 0 < Q) :
    S.lcm (fun i => debt (f i) Q) = debt (S.lcm f) Q := by
  have h (z : ℕ) : S.lcm (fun i => debt (f i) Q) ∣ z ↔ debt (S.lcm f) Q ∣ z := by
    simp only [Finset.lcm_dvd_iff,iff_mul hq]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem meet (S : Finset ι) (f : ι → ℕ) (hq : 0 < Q) :
    S.gcd (fun i => debt (f i) Q) = debt (S.gcd f) Q := by
  let u := (S.gcd f).gcd Q
  apply Nat.dvd_antisymm
  · rw [debt,Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _),mul_comm]
    apply Finset.dvd_gcd
    intro i hi
    have ht : u ∣ (f i).gcd Q :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd hi)) (Nat.gcd_dvd_right _ _)
    apply (Nat.mul_dvd_mul (Finset.gcd_dvd hi) ht).trans
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).dvd
  · apply Finset.dvd_gcd
    intro i hi
    exact (iff_mul hq).mpr ((Finset.gcd_dvd hi).trans ((iff_mul hq).mp dvd_rfl))

theorem commute (S : Finset ι) (f : ι → ℕ) (hq : 0 < Q) (r : ℕ) :
    level S (fun i => debt (f i) Q) r = debt (level S f r) Q := by
  unfold level
  rw [← join _ _ hq]
  exact Finset.lcm_congr rfl fun U _ => meet U f hq

theorem extra (hf : ∀ i ∈ S, 0 < f i) (hq : 0 < Q) :
    (∏ i ∈ S, debt (f i) Q) =
      debt (S.lcm f) Q * ∏ r ∈ Ioc 1 #S, debt (level S f r) Q := by
  have hp (i) (hi : i ∈ S) : 0 < debt (f i) Q :=
    Nat.div_pos (Nat.gcd_le_left _ (hf i hi)) (Nat.gcd_pos_of_pos_right _ hq)
  rw [← lcm_loss S _ hp,join S f hq]
  congr 1
  exact prod_congr rfl fun r _ => commute S f hq r

theorem rows (hg : ∀ j ∈ T, 0 < g j) (hd : ∀ i ∈ S, ∀ j ∈ T, 0 < D i j)
    (he : ∀ i ∈ S, ∀ j ∈ T, (f i).gcd (D i j) = (f i).gcd (g j)) :
    ∀ i ∈ S, debt (f i) (T.lcm (D i)) = debt (f i) (T.lcm g) := by
  intro i hi
  unfold debt
  rw [← carrier_eq _ (hd i hi),← carrier_eq _ hg]
  exact congrArg (fun x => f i / x) (Finset.lcm_congr rfl (he i hi))

theorem table (hg : ∀ j ∈ T, 0 < g j) (hd : ∀ i ∈ S, ∀ j ∈ T, 0 < D i j)
    (he : ∀ i ∈ S, ∀ j ∈ T, (f i).gcd (D i j) = (f i).gcd (g j)) :
    S.lcm (fun i => debt (f i) (T.lcm (D i))) = debt (S.lcm f) (T.lcm g) :=
  (Finset.lcm_congr rfl (rows hg hd he)).trans
    (join S f (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun j hj => (hg j hj).ne')))


theorem distance (x y : ℕ) : x.gcd (Nat.dist x y) = x.gcd y := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      simpa only [Nat.sub_add_cancel h] using
        (dvd_add (Nat.gcd_dvd_right x (y-x)) (Nat.gcd_dvd_left x (y-x)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      simpa only [Nat.sub_sub_self h] using
        (Nat.dvd_sub (Nat.gcd_dvd_left x (x-y)) (Nat.gcd_dvd_right x (x-y)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem offsets {U V : Finset ℕ} (n : ℕ) (hv : ∀ j ∈ V, 0 < n + j) (hs : Disjoint U V) :
    U.lcm (fun i => debt (n + i) (V.lcm (Nat.dist i))) =
      debt (U.lcm (n + ·)) (V.lcm (n + ·)) := by
  apply table hv
  · exact fun _ hi _ hj => Nat.dist_pos_of_ne fun h => disjoint_left.mp hs hi (h.symm ▸ hj)
  · intro i _ j _
    rw [show Nat.dist i j = Nat.dist (n + i) (n + j) by unfold Nat.dist; omega,distance]

end Erdos677.ShiftLevels
