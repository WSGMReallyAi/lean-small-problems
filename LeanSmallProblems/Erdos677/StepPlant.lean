module

public import LeanSmallProblems.Erdos677.StepCRT
public import LeanSmallProblems.Erdos677.StepTransfer

/-!
# 预分配后的一侧连续实现定理

低层 h,e 的最小公倍数相同。a,b 可以是给定矩阵的行积和列积。
只需检验这两组预分配的总积、互素与逐位置的单位同余。
-/

@[expose] public section
namespace Erdos677.StepPlant
open Finset StepTransfer

variable {S : Finset ℕ} {W z : ℕ} {a b h e r s : ℕ → ℕ}

theorem plant (hw : 0 < W) (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → j - i ∣ W)
    (hh : ∀ i ∈ S, 0 < h i ∧ h i ∣ W ∧ z + i = h i * r i)
    (hl : S.lcm h = S.lcm e)
    (hu : ∀ i ∈ S, (r i).Coprime W ∧ (s i).Coprime W)
    (ha : ∀ i ∈ S, 0 < a i) (hc : ∀ i ∈ S, (a i).Coprime W)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hb : Set.Pairwise S (fun i j => (b i).Coprime (b j)))
    (he : ∏ i ∈ S, a i = ∏ i ∈ S, b i)
    (hm : ∀ i ∈ S, r i * b i ≡ s i * a i [MOD W]) (H : ℕ) :
    ∃ (x : ℕ) (t : ℕ → ℕ), H ≤ x ∧ x ≡ z [MOD W ^ 2] ∧
      (∀ i ∈ S, x + i = h i * (a i * t i) ∧
        a i * t i ≡ r i [MOD W] ∧ b i * t i ≡ s i [MOD W]) ∧
      (∀ i ∈ S, ∀ j ∈ S, (t i).Coprime (b j)) ∧
      Set.Pairwise S (fun i j => (b i * t i).Coprime (b j * t j)) ∧
      S.lcm (fun i => x + i) = S.lcm (fun i => e i * (b i * t i)) ∧
      S.lcm (fun i => x + i) = S.lcm h * (∏ i ∈ S, a i) * ∏ i ∈ S, t i := by
  obtain ⟨x,t,hx,hz,hf⟩ := StepCRT.realize hw ha hc hp hh H
  have hs := units hc hm (t := t) (fun i hi => (hf i hi).2.1)
  have hx₁ (i) (hi : i ∈ S) : (a i * t i).Coprime W :=
    (hf i hi).2.1.gcd_eq.trans (hu i hi).1.gcd_eq_one
  have hy₁ (i) (hi : i ∈ S) : (b i * t i).Coprime W :=
    (hs i hi).gcd_eq.trans (hu i hi).2.gcd_eq_one
  have hx₂ := separate hd hx₁ (x := x)
    (fun i hi => by rw [(hf i hi).1]; exact dvd_mul_left _ _)
  have ht (i) (hi : i ∈ S) := (hf i hi).2.2
  have hy₂ := transport hx₂ ht he hb
  have hw' : S.lcm h ∣ W := lcm_dvd fun i hi => (hh i hi).2.1
  have hx₃ : S.lcm (fun i => x + i) = S.lcm h * (∏ i ∈ S, a i) * ∏ i ∈ S, t i := by
    rw [lcm_congr rfl (fun i hi => (hf i hi).1),
      join hx₂ (fun i hi => Nat.Coprime.of_dvd_right hw' (hx₁ i hi)),
      prod_mul_distrib, mul_assoc]
  refine ⟨x,t,hx,hz,fun i hi => ⟨(hf i hi).1,(hf i hi).2.1,hs i hi⟩,
    shift hx₂ ht he,hy₂,?_,hx₃⟩
  rw [hx₃,join hy₂ (h := e) (fun i hi => Nat.Coprime.of_dvd_right
    (hl ▸ hw' : S.lcm e ∣ W) (hy₁ i hi)),prod_mul_distrib,hl,he,mul_assoc]

end Erdos677.StepPlant
