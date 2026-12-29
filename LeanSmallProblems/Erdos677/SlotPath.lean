module

public import LeanSmallProblems.Erdos677.SlotShape

/-!
# 相邻放大倍数共同消耗两侧损耗

沿整条路径同时取积。允许同一个素数在多条边上重复出现。
-/

@[expose] public section
namespace Erdos677.SlotPath
open Finset SlotSpan SlotPair SlotBalance

variable {n H : ℕ} {r c f g : ℕ → ℕ}

lemma mono {x y a b : ℕ} (hx : x ∣ a) (hy : y ∣ b) : x.gcd y ∣ a.gcd b :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hx) ((Nat.gcd_dvd_right _ _).trans hy)

theorem path (f : ℕ → ℕ) (n : ℕ) :
    (range (n + 1)).lcm f * (∏ i ∈ range n, (f i).gcd (f (i + 1))) ∣
      ∏ i ∈ range (n + 1), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := (range (n + 1)).lcm f
    have hd : (f n).gcd (f (n + 1)) ∣ a.gcd (f (n + 1)) :=
      mono (dvd_lcm (mem_range.mpr (Nat.lt_succ_self n))) dvd_rfl
    have hu : a.lcm (f (n + 1)) * (f n).gcd (f (n + 1)) ∣ a * f (n + 1) := by
      rw [← Nat.gcd_mul_lcm a (f (n + 1)),mul_comm (a.lcm _)]
      exact Nat.mul_dvd_mul hd dvd_rfl
    rw [prod_range_succ (fun i => (f i).gcd (f (i + 1))),prod_range_succ f (n + 1),
      range_add_one,lcm_insert]
    change (f (n + 1)).lcm a * (_ * _) ∣ _
    rw [Nat.lcm_comm,mul_comm (∏ i ∈ range n, (f i).gcd (f (i + 1))),← mul_assoc]
    apply dvd_trans (Nat.mul_dvd_mul hu dvd_rfl)
    rw [mul_right_comm]
    exact Nat.mul_dvd_mul ih dvd_rfl

def cost (n : ℕ) (c : ℕ → ℕ) := ∏ i ∈ range n, factor n c i (i + 1)

theorem charge (hp : primitive n r c) (hf : ∀ i ≤ n, 0 < f i)
    (hs : ∀ i ≤ n, gap n c / c i ∣ f i)
    (hb : (∏ i ∈ range (n + 1), f i) ∣ H * (range (n + 1)).lcm f) :
    cost n c ∣ H := by
  have h : cost n c ∣ ∏ i ∈ range n, (f i).gcd (f (i + 1)) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have he := mem_range.mp hi
    rw [SlotShape.common (fun j hj => (hp j hj).2.1) (by omega : i ≤ n) (by omega)]
    exact mono (hs i (by omega)) (hs _ (by omega))
  have h₀ : 0 < (range (n + 1)).lcm f := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun i hi => (hf i (Nat.le_of_lt_succ (mem_range.mp hi))).ne')
  apply Nat.dvd_of_mul_dvd_mul_left h₀
  rw [mul_comm _ H]
  exact (Nat.mul_dvd_mul dvd_rfl h).trans ((path f n).trans hb)

theorem both {J : ℕ} (hp : primitive n r c)
    (hx : (∏ i ∈ range (n + 1), point n r c i) ∣ H * (range (n + 1)).lcm (point n r c))
    (hy : (∏ i ∈ range (n + 1), (point n r c i + gap n c)) ∣
      J * (range (n + 1)).lcm (fun i => point n r c i + gap n c)) :
    cost n c ∣ H.gcd J := by
  have h (i) (hi : i ≤ n) : 0 < point n r c i :=
    Nat.mul_pos (hp i hi).1 (SlotShape.pos hp hi)
  have he (i) : gap n c / c i ∣ point n r c i := dvd_mul_left _ _
  exact Nat.dvd_gcd (charge hp h (fun i _ => he i) hx)
    (charge hp (fun i hi => Nat.add_pos_left (h i hi) _)
      (fun i hi => dvd_add (he i) (Nat.div_dvd_of_dvd (divides c hi))) hy)

end Erdos677.SlotPath
