module

public import LeanSmallProblems.Erdos677.Jets
public import LeanSmallProblems.Erdos677.Carry

/-!
# 局部消失阶、极点与实际的整数间隔
-/

@[expose] public section
namespace Erdos677.PolePrice
open Finset Packets Eliminate Erdos677.Height
noncomputable section

variable {x y k b R : ℕ} {e δ : ℕ × ℕ → ℕ}

/-- 单格允许先换局部整数坐标，并乘一个与该格高层因子互素的数。 -/
def localProof (u b r : ℕ) : Prop :=
  ∃ (a t c : ℕ) (F G : Bi), u ∣ a ∧ u ∣ t ∧ u.Coprime c ∧
    atPair a t F = 0 ∧ (atPair a t G).natAbs = c * b ∧ jet F G 0 0 r

theorem cellPower {u b r : ℕ} (h : localProof u b r) : u ^ r ∣ b := by
  obtain ⟨a,t,c,F,G,ha,ht,hc,hF,hG,hj⟩ := h
  have hd := Int.natAbs_dvd_natAbs.mpr (jet_dvd hF hj)
  rw [Int.natAbs_pow,Int.natAbs_natCast,hG,cell,Nat.add_zero,Nat.add_zero] at hd
  exact (hc.pow_left r).dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd (Nat.dvd_gcd ha ht) r).trans hd)

def weight (x y k : ℕ) (e : ℕ × ℕ → ℕ) :=
  ∏ z ∈ grid k, packet x y k z ^ e z

theorem pack (h : ∀ z ∈ grid k, packet x y k z ^ e z ∣ b) : weight x y k e ∣ b := by
  unfold weight
  apply prod_dvd_of_isRelPrime _ h
  intro z hz w hw hne
  exact Nat.coprime_iff_isRelPrime.mp
    ((Packets.coprime x y le_rfl hz hw hne).pow _ _)

theorem positive (x y k : ℕ) (e : ℕ × ℕ → ℕ) : 0 < weight x y k e :=
  prod_pos fun _ hz => pow_pos (packet_pos x y k hz) _

def base (x k : ℕ) := ∏ i ∈ Ioc 0 k, low x k i

lemma split (he : lcmInterval x k = lcmInterval y k) :
    prodI x k = base x k * ∏ z ∈ grid k, packet x y k z := by
  have hp : prodI x k = ∏ i ∈ Ioc 0 k, (x + i) := by
    clear he
    induction k with
    | zero => simp [prodI]
    | succ k ih =>
      have hI := Ioc_add_succ 0 k
      simp only [zero_add] at hI
      rw [hI,prod_insert (by simp),← ih,prodI]
      ring
  rw [hp,base,grid,prod_product,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (edges he hi).1

/-- 只要各格接触阶与允许极点阶之和为 R，就可在全表精确配平。 -/
theorem balance (he : lcmInterval x k = lcmInterval y k)
    (hs : ∀ z ∈ grid k, e z + δ z = R) :
    weight x y k e * (base x k ^ R * weight x y k δ) = prodI x k ^ R := by
  rw [split he,mul_pow,mul_left_comm]
  congr 1
  rw [weight,weight,← prod_mul_distrib,← prod_pow]
  exact prod_congr rfl fun i hi => by rw [← pow_add,hs i hi]

/-- 分母与极点均按实际整数计费，不含随阶数或长度隐藏的常数。 -/
theorem exact_cost (he : lcmInterval x k = lcmInterval y k)
    (hs : ∀ z ∈ grid k, e z + δ z = R)
    (hj : ∀ z ∈ grid k, localProof (packet x y k z) b (e z)) :
    ∃ t : ℕ, b = weight x y k e * t ∧
      base x k ^ R * weight x y k δ * b = prodI x k ^ R * t := by
  obtain ⟨t,ht⟩ := pack (fun z hz => cellPower (hj z hz))
  refine ⟨t,ht,?_⟩
  rw [ht,← balance he hs]
  ring

theorem prevent (he : lcmInterval x k = lcmInterval y k)
    (hs : ∀ z ∈ grid k, e z + δ z = R)
    (hj : ∀ z ∈ grid k, localProof (packet x y k z) b (e z)) (hb : 0 < b)
    (hlt : base x k ^ R * weight x y k δ * b < prodI x k ^ R) : False := by
  obtain ⟨t,ht,h⟩ := exact_cost he hs hj
  have hp : 0 < t := Nat.pos_of_ne_zero fun hh => by simp [ht,hh] at hb
  rw [h] at hlt
  exact (Nat.le_mul_of_pos_right _ hp).not_gt hlt

end
end Erdos677.PolePrice
