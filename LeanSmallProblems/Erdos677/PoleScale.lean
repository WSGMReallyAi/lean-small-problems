module

public import LeanSmallProblems.Erdos677.ContactMass
public import LeanSmallProblems.Erdos677.PolePrice

/-!
# 对所有真实碰撞，单格高层因子的上下幂次趋于 1/k
-/

@[expose] public section
namespace Erdos677.PoleScale
open Finset Packets
noncomputable section

variable {k a b i j : ℕ}

def boost (k : ℕ) := k * (k - 1) / 2 + 1

lemma room {d w : ℕ} (hd : 0 < d) (hw : w < k * d) :
    w * boost k < ∑ j ∈ range k, (d * boost k - 1 + 1 - j) := by
  have ht : 0 < boost k := Nat.succ_pos _
  rw [Nat.sub_add_cancel (Nat.mul_pos hd ht)]
  have hh := sum_le_sum (s := range k)
    (fun i _ => show d * boost k ≤ d * boost k - i + i by omega)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_range_id,← mul_assoc] at hh
  have hp := Nat.mul_le_mul_right (boost k) (Nat.succ_le_of_lt hw)
  rw [Nat.succ_mul] at hp
  unfold boost at *
  omega

/-- 只放大同一行上另外 k-1 格的阶数，次数的选择先于起点。 -/
theorem lower (hk : 0 < k) (hab : k * a < b)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      m ^ a < packet m n k (i,j) ^ b := by
  let t := boost k
  have ht : 0 < t := Nat.succ_pos _
  have ha : a < b := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hk) hab
  have hcost : (k-1) * b < k * (b-a) := by
    rw [Nat.sub_mul,one_mul,Nat.mul_sub]
    have := Nat.le_mul_of_pos_left b hk
    omega
  let T := (Ioc 0 k).erase j
  let S := T.image (fun l => (i,l))
  have hs : S ⊆ grid k := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hi,(mem_erase.mp hl).2⟩
  have hcard : #S ≤ k - 1 := card_image_le.trans (by
    unfold T
    rw [card_erase_of_mem hj,Nat.card_Ioc,Nat.sub_zero])
  let D := (b-a) * t - 1
  have cap : (∑ _ ∈ S, b*t) < ∑ l ∈ range k, (D + 1 - l) := by
    rw [sum_const,smul_eq_mul,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right b hcard))
      (room (Nat.sub_pos_of_lt ha) hcost)
  obtain ⟨C,hC⟩ := ContactMass.weighted (e := fun _ => b*t) (D := D) hk hs cap
  refine ⟨C * Nat.lcmUpto k ^ (b*t),fun m n hm he hh => ?_⟩
  have hu := hC m n hm he
  have hinj : Function.Injective (fun l : ℕ => (i,l)) := fun _ _ h => congrArg Prod.snd h
  rw [ContactMass.mass,prod_image hinj.injOn,prod_pow] at hu
  have hp : m ≤ (∏ l ∈ T, packet m n k (i,l)) * (Nat.lcmUpto k * packet m n k (i,j)) := by
    apply (Nat.le_add_right m i).trans
    rw [(Height.edges he hi).1,Height.rows,← prod_erase_mul _ _ hj,mul_left_comm _ (Nat.lcmUpto k)]
    exact Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (Nat.lcmUpto_pos _))
  have hd : D + 1 + a*t = b*t := by
    unfold D
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.sub_pos_of_lt ha) ht),← add_mul,
      Nat.sub_add_cancel ha.le]
  by_contra! hn
  have hq : packet m n k (i,j) ^ (b*t) ≤ m ^ (a*t) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hn t
  have hmp : 0 < m := by omega
  have hz := Nat.pow_le_pow_left hp (b*t)
  rw [mul_pow,mul_pow] at hz
  apply lt_irrefl (m ^ (b*t))
  refine lt_of_le_of_lt (hz.trans (Nat.mul_le_mul hu (Nat.mul_le_mul_left _ hq))) ?_
  calc
    _ = C * Nat.lcmUpto k ^ (b*t) * m ^ (D + a*t) := by rw [pow_add]; ring
    _ < m * m ^ (D + a*t) := Nat.mul_lt_mul_of_pos_right hh (pow_pos hmp _)
    _ = m ^ (b*t) := by rw [← pow_succ',show D + a*t + 1 = b*t by omega]

theorem upper (hk : 0 < k) (hab : b < k * a) {z : ℕ × ℕ} (hz : z ∈ grid k) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      packet m n k z ^ b < m ^ a := by
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hab
  let D := a * boost k - 1
  have cap : (∑ _ ∈ ({z} : Finset (ℕ × ℕ)), b * boost k) <
      ∑ l ∈ range k, (D + 1 - l) := by
    rw [sum_singleton]
    exact room ha hab
  obtain ⟨C,hC⟩ := ContactMass.weighted (e := fun _ => b * boost k) (D := D)
    hk (singleton_subset_iff.mpr hz) cap
  refine ⟨C,fun m n hm he hh => ?_⟩
  have hu := hC m n hm he
  rw [ContactMass.mass,prod_singleton] at hu
  by_contra! hn
  have ht : 0 < boost k := Nat.succ_pos _
  have hq := Nat.pow_le_pow_left hn (boost k)
  rw [← pow_mul,← pow_mul] at hq
  have hl := Nat.mul_lt_mul_of_pos_right hh (pow_pos (by omega : 0 < m) D)
  rw [← pow_succ',show D + 1 = a * boost k from Nat.sub_add_cancel (Nat.mul_pos ha ht)] at hl
  exact hl.not_ge (hq.trans hu)

end
end Erdos677.PoleScale
