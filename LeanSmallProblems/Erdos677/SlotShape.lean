module

public import LeanSmallProblems.Erdos677.SlotCriterion
public import LeanSmallProblems.Erdos677.SlotPair

/-!
# 有缺项时的平移与局部放大因子

分子分母平衡仍对应两个共同形状的最小公倍数相等。
一对位置的放大倍数恰为它们的两个还原因子之最大公因数。
-/

@[expose] public section
namespace Erdos677.SlotShape
open Finset SlotBalance SlotSpan SlotPair MirrorCost

variable {n i j : ℕ} {r c : ℕ → ℕ}

lemma pos (hp : primitive n r c) (hi : i ≤ n) : 0 < gap n c / c i :=
  Nat.div_pos (Nat.le_of_dvd (SlotSpan.pos fun j hj => (hp j hj).2.1)
    (divides c hi)) (hp i hi).2.1

lemma cut (hp : primitive n r c) (hi : i ≤ n) :
    debt (point n r c i) (gap n c) = r i ∧
      debt (point n r c i + gap n c) (gap n c) = r i + c i := by
  generalize ht : gap n c / c i = t
  have hu : 0 < t := ht ▸ pos hp hi
  have hs := (hp i hi).2.2
  have hh : gap n c = c i * t := by rw [← ht,recover c hi]
  rw [point,ht,hh,← add_mul]
  exact ⟨single hu hs,single hu (by simpa using hs)⟩

theorem translate (hp : primitive n r c) :
    (range (n + 1)).lcm (point n r c) =
      (range (n + 1)).lcm (fun i => point n r c i + gap n c) ↔ balanced n r c := by
  have he (i) (hi : i ∈ range (n + 1)) : 0 < point n r c i :=
    let hv := Nat.le_of_lt_succ (mem_range.mp hi)
    Nat.mul_pos (hp i hv).1 (pos hp hv)
  have hd := SlotSpan.pos fun i hi => (hp i hi).2.1
  have eq₁ := Finset.lcm_congr (s₁ := range (n + 1)) rfl
    (fun i hi => (cut hp (Nat.le_of_lt_succ (mem_range.mp hi))).1)
  have eq₂ := Finset.lcm_congr (s₁ := range (n + 1)) rfl
    (fun i hi => (cut hp (Nat.le_of_lt_succ (mem_range.mp hi))).2)
  rw [cancel he hd (fun i _ => rfl),balanced,eq₁,eq₂]

lemma common (hc : ∀ i ≤ n, 0 < c i) (hi : i ≤ n) (hj : j ≤ n) :
    factor n c i j = (gap n c / c i).gcd (gap n c / c j) := by
  have hp := SlotSpan.pos hc
  have hf := Nat.div_dvd_of_dvd (divides c hi)
  have hg := Nat.div_dvd_of_dvd (divides c hj)
  have ht := Nat.div_lcm_eq_div_gcd hf hg
  rw [Nat.div_div_self (divides c hi) hp.ne',Nat.div_div_self (divides c hj) hp.ne'] at ht
  rw [factor,ht,Nat.div_div_self ((Nat.gcd_dvd_left _ _).trans hf) hp.ne']

theorem test (hc : ∀ i ≤ n, 0 < c i) (hi : i ≤ n) (hj : j ≤ n) :
    point n r c j = point n r c i + 1 ↔
      (gap n c / c i).Coprime (gap n c / c j) ∧
      det r c i j = (c i).gcd (c j) := by
  rw [SlotPair.one hc hi hj,Nat.Coprime,← common hc hi hj]
  apply and_congr_left'
  have hd := dvd c hi hj
  constructor
  · intro h
    rw [factor,h,Nat.div_self (SlotSpan.pos hc)]
  · intro h
    have he := Nat.div_mul_cancel hd
    rwa [← factor,h,one_mul] at he

end Erdos677.SlotShape
