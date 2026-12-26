module

public import LeanSmallProblems.Erdos677.ExponentialDeficit
public import LeanSmallProblems.Erdos677.AuxBound

/-!
# 两侧缺额和行列式的精确关系

将周期损耗和两侧最小公倍数分别约分。剩余的公共因子同时整除周期系数之积
与两侧缺额之积，去掉它以后，任何模数上的行列式检验都可直接作用于缺额之差。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Period Alignment.Sieve

variable {m n k C D W : ℕ}

def gapWeight (m n k : ℕ) :=
  (coef n m k * gap n m k).gcd (coef m n k * gap m n k)

def gapScale (m n k : ℕ) := coef n m k * coef m n k / gapWeight m n k

theorem gap_pos (m n k : ℕ) : 0 < gap m n k :=
  Nat.div_pos (Nat.gcd_le_left _ (lcmInterval_pos _ _))
    (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))

theorem gap_coprime (m n k : ℕ) : (gap m n k).Coprime (gap n m k) := by
  unfold gap common
  rw [Nat.gcd_comm (lcmInterval n k)]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _))

theorem gap_recover (m n k : ℕ) : common m n k * gap m n k = lcmInterval m k :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem gap_product (m n k : ℕ) :
    prodI m k = ((loss m k).gcd (loss n k) * common m n k) * (coef m n k * gap m n k) := by
  have hh : (loss m k).gcd (loss n k) * coef m n k = loss m k :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [mul_mul_mul_comm,hh,gap_recover,recover]

theorem gapWeight_pos (m n k : ℕ) : 0 < gapWeight m n k :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (coef_pos _ _ _) (gap_pos _ _ _))

private theorem cross_dvd {a b u v : ℕ} (hc : u.Coprime v) :
    (a*u).gcd (b*v) ∣ a*b := by
  have hd := Nat.dvd_gcd
    ((Nat.gcd_dvd_left (a*u) (b*v)).trans (show a*u ∣ a*b*u by
      rw [mul_right_comm]; exact dvd_mul_right _ _))
    ((Nat.gcd_dvd_right (a*u) (b*v)).trans (show b*v ∣ a*b*v by
      rw [mul_assoc]; exact dvd_mul_left _ _))
  rwa [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hd

theorem gapWeight_dvd (m n k : ℕ) : gapWeight m n k ∣ coef n m k * coef m n k :=
  cross_dvd (gap_coprime n m k)

theorem gapWeight_dvd_gaps (m n k : ℕ) : gapWeight m n k ∣ gap n m k * gap m n k := by
  unfold gapWeight
  rw [mul_comm (coef n m k),mul_comm (coef m n k)]
  exact cross_dvd (Period.coprime n m k)

theorem gapScale_pos (m n k : ℕ) : 0 < gapScale m n k :=
  Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _))
    (gapWeight_dvd _ _ _)) (gapWeight_pos _ _ _)

theorem gapScale_dvd (m n k : ℕ) : gapScale m n k ∣ coef n m k * coef m n k :=
  Nat.div_dvd_of_dvd (gapWeight_dvd m n k)

theorem gapWeight_scale (m n k : ℕ) :
    gapWeight m n k * gapScale m n k = coef n m k * coef m n k :=
  Nat.mul_div_cancel' (gapWeight_dvd m n k)

/-- 两个约分过程留下的有序比恰好约去同一个公共因子。 -/
theorem gapWeight_mul (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    gapWeight m n k * C = coef n m k * gap n m k ∧
    gapWeight m n k * D = coef m n k * gap m n k := by
  have he : prodI m k * (coef n m k * gap n m k) =
      prodI n k * (coef m n k * gap m n k) := by
    rw [gap_product m n k,gap_product n m k,Nat.gcd_comm (loss n k),
      show common n m k = common m n k from Nat.gcd_comm _ _]
    ring
  obtain ⟨t,ht,ht'⟩ := ray hp hc he
  rw [gapWeight,ht,ht',Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem delta_gap (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    delta m n k C D = gapScale m n k * Nat.dist (gap m n k) (gap n m k) := by
  have he : delta m n k C D = Nat.dist (D * coef n m k) (C * coef m n k) := by
    rw [delta,det,← Nat.cast_mul,← Nat.cast_mul,Nat.dist]
    omega
  obtain ⟨hu,hv⟩ := gapWeight_mul hp hc
  apply Nat.eq_of_mul_eq_mul_left (gapWeight_pos m n k)
  rw [he,← Nat.dist_mul_left,← mul_assoc,← mul_assoc,hu,hv,← mul_assoc,gapWeight_scale,
    ← Nat.dist_mul_left]
  congr 1 <;> ring

/-- 除掉模数与周期修正量的公因数后，剩余精度恰好要求两侧缺额同余。 -/
theorem dvd_delta_iff (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    W ∣ delta m n k C D ↔
    W / W.gcd (gapScale m n k) ∣ Nat.dist (gap m n k) (gap n m k) := by
  rw [delta_gap hp hc,Packets.outside_iff (gapScale_pos m n k)]

/-- 两侧已约成互素数，所以它们的乘积与绝对差互素。 -/
theorem gap_prod_coprime_dist (m n k : ℕ) :
    (gap n m k * gap m n k).Coprime (Nat.dist (gap m n k) (gap n m k)) := by
  have hc := gap_coprime n m k
  rcases le_total (gap n m k) (gap m n k) with h|h
  · rw [Nat.dist,Nat.sub_eq_zero_of_le h,add_zero]
    exact Nat.Coprime.mul_left ((Nat.coprime_sub_self_right h).mpr hc)
      ((Nat.coprime_self_sub_right h).mpr hc.symm)
  rw [Nat.dist,Nat.sub_eq_zero_of_le h,zero_add]
  exact Nat.Coprime.mul_left ((Nat.coprime_self_sub_right h).mpr hc)
    ((Nat.coprime_sub_self_right h).mpr hc.symm)

theorem gapWeight_coprime (m n k : ℕ) :
    (gapWeight m n k).Coprime (Nat.dist (gap m n k) (gap n m k)) :=
  Nat.Coprime.of_dvd_left (gapWeight_dvd_gaps m n k) (gap_prod_coprime_dist m n k)

/-- 仅凭行列式和周期对即可恢复所有未约去的周期因子。 -/
theorem gcd_delta (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    (coef n m k * coef m n k).gcd (delta m n k C D) = gapScale m n k := by
  rw [delta_gap hp hc,← gapWeight_scale,mul_comm (gapWeight m n k),Nat.gcd_mul_left,
    (gapWeight_coprime m n k).gcd_eq_one,mul_one]

theorem dist_eq_delta_div (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    Nat.dist (gap m n k) (gap n m k) =
      delta m n k C D / (delta m n k C D).gcd (coef n m k * coef m n k) := by
  rw [Nat.gcd_comm,gcd_delta hp hc,delta_gap hp hc,Nat.mul_div_cancel_left _
    (gapScale_pos m n k)]

end Erdos677.Auxiliary
