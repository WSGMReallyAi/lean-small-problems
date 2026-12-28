module

public import LeanSmallProblems.Erdos677.ContactMass
public import LeanSmallProblems.Erdos677.RaySplitMass

/-!
# 离开有限高度后，全部格子必须同时承载互素因子

对一行除指定格以外的 k-1 个位置同时消去。每个剩余格都有统一幂下界，
并且共同最小公倍数必须至少有 k² 个不同素因子。
-/

@[expose] public section
namespace Erdos677.ContactDense
open Finset Packets ContactCover
noncomputable section

variable {k i j m n : ℕ}

theorem one (hk : 0 < k) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    ∃ C : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
      m ≤ C * packet m n k (i,j) ^ order k := by
  let T := (Ioc 0 k).erase j
  let S := T.image (fun b => (i,b))
  have hs : S ⊆ grid k := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hi,(mem_erase.mp hb).2⟩
  have h₀ : #T < k := by unfold T; rw [card_erase_of_mem hj,Nat.card_Ioc]; omega
  have hcost : (∑ _ ∈ S, order k) < ∑ l ∈ range k, (order k - 1 + 1 - l) := by
    rw [sum_const,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ card_image_le) (room h₀)
  obtain ⟨C,hC⟩ := ContactMass.weighted (e := fun _ => order k)
    (D := order k - 1) hk hs hcost
  refine ⟨C * Nat.lcmUpto k ^ order k,fun m n hm he => ?_⟩
  have hh := hC m n hm he
  have hinj : Function.Injective (fun b : ℕ => (i,b)) := fun _ _ h => congrArg Prod.snd h
  rw [ContactMass.mass,prod_image hinj.injOn,prod_pow] at hh
  have hp : m ≤ (∏ b ∈ T, packet m n k (i,b)) * (Nat.lcmUpto k * packet m n k (i,j)) := by
    apply (Nat.le_add_right m i).trans
    rw [(Height.edges he hi).1,Height.rows,← prod_erase_mul _ _ hj,mul_left_comm _ (Nat.lcmUpto k)]
    exact Nat.mul_le_mul_right _ (Nat.gcd_le_right _ (Nat.lcmUpto_pos _))
  have hr := ContactStop.cancel (by omega : 0 < m)
    (show 0 < order k by unfold order; omega) hp hh
  rwa [mul_pow,← mul_assoc] at hr

theorem uniform (hk : 0 < k) :
    ∃ C : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
      ∀ z ∈ grid k, m ≤ C * packet m n k z ^ order k := by
  choose f hf using fun z : ↥(grid k) => one hk (mem_product.mp z.property).1
    (mem_product.mp z.property).2
  exact ⟨univ.sup f,fun m n hm he z hz => (hf ⟨z,hz⟩ m n hm he).trans
    (Nat.mul_le_mul_right _ (le_sup (f := f) (mem_univ (⟨z,hz⟩ : ↥(grid k)))))⟩

theorem dense (hk : 0 < k) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      (∀ z ∈ grid k, 1 < packet m n k z) ∧ k ^ 2 ≤ #(lcmInterval m k).primeFactors := by
  obtain ⟨C,hC⟩ := uniform hk
  refine ⟨C,fun m n hm he hh => ?_⟩
  have hp (z) (hz : z ∈ grid k) : 1 < packet m n k z := by
    by_contra! h
    have h₁ := (hC m n hm he z hz).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    rw [one_pow,mul_one] at h₁
    exact hh.not_ge h₁
  refine ⟨hp,?_⟩
  have hcard : #(grid k) = k ^ 2 := by simp [grid,card_product,sq]
  rw [← hcard]
  apply Ray.split_card_le (a := fun z => lcmInterval m k / packet m n k z)
    (lcmInterval_pos _ _) _ _ hp
  · intro z hz
    have := mem_Ioc.mp (mem_product.mp hz).1
    exact Nat.div_mul_cancel ((packet_dvd _ _ _ _).trans
      ((Nat.gcd_dvd_left (m+z.1) (n+z.2)).trans (dvd_lcmInterval (by omega) (by omega))))
  exact fun _ hz _ hw hne => Packets.coprime m n le_rfl hz hw hne

end
end Erdos677.ContactDense
