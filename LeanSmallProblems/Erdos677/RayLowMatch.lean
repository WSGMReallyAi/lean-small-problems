module

public import LeanSmallProblems.Erdos677.RayInterval

/-!
# 低层配对代价逐素数计算

在同一素数的不同幂层上，两段可能轮流多一个倍数。先按层取正部，再求和，
就能保留这种相消。两侧代价之积仍整除由长度、间距和镜像中心决定的预算。
-/

@[expose] public section
namespace Erdos677.RayLowMatch
open Finset RayInterval RaySort MirrorCost Period

variable {x y k p r q d H : ℕ}

lemma amount {a b t N : ℕ} (ha : a ≤ N) :
    (∑ i ∈ Ioc t N, if i ≤ a ∧ ¬ i ≤ b then 1 else 0 : ℕ) = a - t - (b - t) := by
  rw [sum_boole,show {i ∈ Ioc t N | i ≤ a ∧ ¬ i ≤ b} = Ioc (max t b) a by
    ext i; simp only [mem_filter,mem_Ioc]; omega,Nat.card_Ioc,Nat.cast_id]
  omega

lemma entry (x k : ℕ) (hr : 0 < r) : 0 < row (block x k) r :=
  RepeatBase.level_pos univ _ (fun i _ => RayInterval.pos _ _ i) hr

lemma unit (x y k : ℕ) (hr : 0 < r) :
    0 < debt (row (block y k) r) (row (block x k) r) :=
  Nat.div_pos (Nat.gcd_le_left _ (entry y k hr)) (Nat.gcd_pos_of_pos_left _ (entry y k hr))

lemma layer (x y k : ℕ) (hp : p.Prime) (hr : 1 < r) :
    (debt (row (block y k) r) (row (block x k) r)).factorization p =
      ∑ e ∈ Ioc 0 (Nat.log p k), if r ≤ (y + k) / p ^ e - y / p ^ e ∧
        ¬ r ≤ (x + k) / p ^ e - x / p ^ e then 1 else 0 := by
  have hr' : 0 < r := by omega
  have hd : row (block y k) r ∣ Nat.lcmUpto k :=
    (RepeatBase.level_antitone univ (block y k) (fun i _ => RayInterval.pos _ _ i)
      (by decide : 0 < 2) hr).trans
      ((RepeatBase.level_two univ _ (fun i _ => RayInterval.pos y k i)).dvd.trans (repeated y k))
  have hb := (Nat.factorization_prime_le_iff_dvd (entry y k hr').ne'
    (Nat.lcmUpto_pos _).ne').mpr hd p hp
  rw [Nat.factorization_lcmUpto k hp] at hb
  let A := (row (block y k) r).factorization p
  let B := (row (block x k) r).factorization p
  calc
    _ = A - B := by
      rw [debt,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
        Nat.factorization_gcd (entry y k hr').ne' (entry x k hr').ne',Finsupp.inf_apply]
      unfold A B
      omega
    _ = ∑ e ∈ Ioc 0 (Nat.log p k), if e ≤ A ∧ ¬ e ≤ B then 1 else 0 := by
      simpa using (amount (t := 0) (b := B) hb).symm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      unfold A B
      simp only [← hp.pow_dvd_iff_le_factorization (entry y k hr').ne',
        ← hp.pow_dvd_iff_le_factorization (entry x k hr').ne',
        multiple y k hp (mem_Ioc.mp he).1 hr',multiple x k hp (mem_Ioc.mp he).1 hr']

theorem valuation (x y : ℕ) (hk : 0 < k) (hp : p.Prime) :
    (low x y k).factorization p =
      ∑ e ∈ Ioc 0 (Nat.log p k), (extra y k (p ^ e) - extra x k (p ^ e)) := by
  rw [low_eq x y hk,Nat.factorization_prod_apply
    (fun r hr => (unit x y k (lt_trans one_pos (mem_Ioc.mp hr).1)).ne')]
  calc
    _ = ∑ r ∈ Ioc 1 k, ∑ e ∈ Ioc 0 (Nat.log p k), if r ≤ (y + k) / p ^ e - y / p ^ e ∧
        ¬ r ≤ (x + k) / p ^ e - x / p ^ e then 1 else 0 :=
      sum_congr rfl fun r hr => layer x y k hp (mem_Ioc.mp hr).1
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      have hd := card_filter_le (univ : Finset (Fin k)) (fun i => p ^ e ∣ block y k i)
      rw [RayInterval.count y k (pow_pos hp.pos e),card_univ,Fintype.card_fin] at hd
      exact amount hd

theorem product (hy : y = x + d) (hH : H = y + x + k + 1) (hd : 0 < d) (hk : 0 < k) :
    low x y k * low y x k ∣ budget k d H := by
  have ht : 0 < cover k d H := Nat.lcm_pos hk (Nat.lcm_pos hd (by omega))
  have hl := Nat.lcmUpto_pos k
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.mul_pos (low_pos x y k) (low_pos y x k)).ne' (budget_pos k d H).ne']
  intro p hp
  rw [budget,Nat.factorization_mul (low_pos _ _ _).ne' (low_pos _ _ _).ne',Finsupp.add_apply,
    valuation x y hk hp,valuation y x hk hp,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply,Nat.factorization_gcd hl.ne' ht.ne',Finsupp.inf_apply,
    Nat.factorization_lcmUpto k hp,← sum_add_distrib]
  have he := amount (t := 0) (a := Nat.log p k)
    (b := (cover k d H).factorization p) le_rfl
  simp only [Nat.sub_zero] at he
  refine le_trans ?_ (show Nat.log p k - (cover k d H).factorization p ≤ _ by omega)
  rw [← he]
  apply sum_le_sum
  intro e he
  by_cases hi : e ≤ (cover k d H).factorization p
  · rw [fixed_layer hy hH hd hk hp ((hp.pow_dvd_iff_le_factorization ht.ne').mpr hi)]
    simp
  rw [ite_eq_left ⟨(mem_Ioc.mp he).2,hi⟩]
  unfold extra
  rw [Nat.add_div (a := x) (pow_pos hp.pos e),Nat.add_div (a := y) (pow_pos hp.pos e)]
  split_ifs <;> omega

end Erdos677.RayLowMatch
