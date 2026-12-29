module

public import LeanSmallProblems.Erdos677.QuotaMix
public import LeanSmallProblems.Erdos677.Leading

/-!
# 固定低层时行余因子严格递增，混合乘积刻画全表
-/

@[expose] public section
namespace Erdos677.QuotaAxis
open Finset Packets QuotaGap QuotaRow QuotaStrong QuotaOriginal

def value (k i x : ℕ) := (x + i) / (x + i).gcd (Nat.lcmUpto k)
def need (k : ℕ) (u : Cell → ℕ) (i : ℕ) := ∏ z ∈ row k i, u z

variable {k i l d x y : ℕ} {u : Cell → ℕ}

lemma positive (hi : i ∈ Ioc 0 k) (x : ℕ) : 0 < value k i x := by
  have h := mem_Ioc.mp hi
  exact Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k))

lemma grow (hx : Nat.lcmUpto k ∣ x + l) (hy : Nat.lcmUpto k ∣ y + l) (h : x < y) (i : ℕ) :
    value k i x < value k i y := by
  have hm := (hx.modEq_zero_nat.trans hy.modEq_zero_nat.symm).add_right_cancel' l
  have hh := (hm.add_right i).gcd_eq
  unfold value
  apply Nat.lt_of_mul_lt_mul_left (a := (x + i).gcd (Nat.lcmUpto k))
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),hh,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  omega

lemma axis (hi : i ∈ Ioc 0 k) (x : ℕ) : value k i x = Height.rows x x k i := by
  have he := (Height.edges (m := x) rfl hi).1
  have hp := Nat.gcd_pos_of_pos_right (x + i) (Nat.lcmUpto_pos k)
  apply Nat.eq_of_mul_eq_mul_left hp
  unfold value
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact he

theorem total (k x : ℕ) : Nat.lcmUpto k * (∏ i ∈ Ioc 0 k, value k i x) = lcmInterval x k := by
  have he := Signal.full_mass x x k
  rw [Nat.gcd_self,Overlap.mass,grid,prod_product] at he
  rw [prod_congr rfl (fun i hi => axis hi x)]
  exact he

lemma product (k : ℕ) (u : Cell → ℕ) :
    Nat.lcmUpto k * (∏ i ∈ Ioc 0 k, need k u i) = target k u := by
  simp only [target,QuotaBand.period,need,row,grid,prod_product,prod_singleton]

lemma single (hp : (grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (hi : i ∈ Ioc 0 k) (hx : check k d l u (row k i) x) :
    need k u i ∣ value k i x := by
  have hh := subset hi
  have ha : (row k i : Set Cell).Pairwise fun i j => (u i).Coprime (u j) :=
    fun _ hz _ hw h => hp (hh hz) (hh hw) h
  rw [need,← lcm_eq_prod (s := row k i) (f := u) ha]
  apply Finset.lcm_dvd
  intro z hz
  have hv := hx.2 z hz
  obtain ⟨a,b⟩ := z
  have he : a = i := mem_singleton.mp (mem_product.mp hz).1
  subst a
  exact hv.trans (QuotaStrong.mono (Nat.lcmUpto_pos k) (Nat.gcd_dvd_left _ _))

end Erdos677.QuotaAxis
