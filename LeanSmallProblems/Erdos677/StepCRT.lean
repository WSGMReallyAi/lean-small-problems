module

public import Mathlib

/-!
# 一侧完全连续的因子分配

W 记录给定的低层，a 是各行预先送出的互素乘积。
可任选足够高的起点下界，余下的 t 同时与全部送出量互素。
-/

@[expose] public section
namespace Erdos677.StepCRT
open Finset

variable {S : Finset ℕ} {W z x : ℕ} {a h r : ℕ → ℕ}

lemma plant (hw : 0 < W) (ha : ∀ i ∈ S, 0 < a i)
    (hc : ∀ i ∈ S, (a i).Coprime W)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j))) (z H : ℕ) :
    ∃ x, H ≤ x ∧ x ≡ z [MOD W ^ 2] ∧ ∀ i ∈ S, x + i ≡ a i [MOD a i ^ 2] := by
  let m := fun i => a i ^ 2
  let P := ∏ i ∈ S, m i
  have hm (i) (hi : i ∈ S) : 0 < m i := pow_pos (ha i hi) _
  have hP : 0 < P := prod_pos hm
  have hcP : P.Coprime (W ^ 2) := Nat.coprime_prod_left_iff.mpr
    fun i hi => ((hc i hi).pow_left _).pow_right _
  let u := fun i => a i + (m i - i % m i)
  obtain ⟨v,hv⟩ := Nat.chineseRemainderOfFinset u m S (fun i hi => (hm i hi).ne')
    (fun i hi j hj he => ((hp hi hj he).pow_left _).pow_right _)
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hcP v z
  let D := P * W ^ 2
  have hd : 0 < D := Nat.mul_pos hP (pow_pos hw _)
  have he : y + H * D ≡ y [MOD D] := by
    simp
  refine ⟨y + H * D, (Nat.le_mul_of_pos_right H hd).trans (Nat.le_add_left _ _),
    (he.of_dvd (dvd_mul_left _ _)).trans hy', ?_⟩
  intro i hi
  have hl := ((he.of_dvd (dvd_mul_right P _)).trans hy).of_dvd (dvd_prod_of_mem m hi)
  have hr : i ≡ i % m i [MOD m i] := (Nat.mod_mod _ _).symm
  apply ((hl.trans (hv i hi)).add hr).trans
  rw [show u i + i % m i = a i + m i by
    unfold u
    rw [add_assoc, Nat.sub_add_cancel (Nat.mod_lt _ (hm i hi)).le]]
  simp [m]

lemma split {u v t : ℕ} (hv : 0 < v) (hd : v ∣ W)
    (he : u ≡ v * t [MOD W ^ 2]) :
    v ∣ u ∧ u / v ≡ t [MOD W] := by
  have h := he.of_dvd (show v * W ∣ W ^ 2 by rw [sq]; exact Nat.mul_dvd_mul hd (dvd_refl W))
  have h₁ : v ∣ u := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  refine ⟨h₁,Nat.ModEq.mul_left_cancel' hv.ne' ?_⟩
  rwa [Nat.mul_div_cancel' h₁]

lemma one {u v t c : ℕ} (hv : 0 < v) (hd : v ∣ W)
    (ha : 0 < c) (hc : c.Coprime W)
    (he : u ≡ v * t [MOD W ^ 2]) (hf : u ≡ c [MOD c ^ 2]) :
    ∃ b, u = v * (c * b) ∧ c * b ≡ t [MOD W] ∧ b.Coprime c := by
  obtain ⟨h₁,h₂⟩ := split hv hd he
  obtain ⟨h₃,h₄⟩ := split ha (dvd_refl c) (by simpa using hf : u ≡ c * 1 [MOD c ^ 2])
  obtain ⟨b,hb⟩ := (Nat.Coprime.of_dvd_right hd hc).symm.mul_dvd_of_dvd_of_dvd h₁ h₃
  rw [hb, mul_assoc, Nat.mul_div_cancel_left _ hv] at h₂
  rw [hb, mul_comm v c, mul_assoc, Nat.mul_div_cancel_left _ ha] at h₄
  exact ⟨b, by rw [hb,mul_assoc], h₂,
    Nat.Coprime.of_dvd_left (dvd_mul_left b v) (show (v * b).Coprime c by
      rw [Nat.Coprime, h₄.gcd_eq, Nat.gcd_one_left])⟩

theorem realize (hw : 0 < W) (ha : ∀ i ∈ S, 0 < a i)
    (hc : ∀ i ∈ S, (a i).Coprime W)
    (hp : Set.Pairwise S (fun i j => (a i).Coprime (a j)))
    (hh : ∀ i ∈ S, 0 < h i ∧ h i ∣ W ∧ z + i = h i * r i) (H : ℕ) :
    ∃ (x : ℕ) (t : ℕ → ℕ), H ≤ x ∧ x ≡ z [MOD W ^ 2] ∧
      ∀ i ∈ S, x + i = h i * (a i * t i) ∧
        a i * t i ≡ r i [MOD W] ∧ (t i).Coprime (a i) := by
  obtain ⟨x,hx,hz,he⟩ := plant hw ha hc hp z H
  have hu (i) (hi : i ∈ S) :=
    one (hh i hi).1 (hh i hi).2.1 (ha i hi) (hc i hi)
      ((hh i hi).2.2 ▸ hz.add_right i : x + i ≡ h i * r i [MOD W ^ 2]) (he i hi)
  choose! t ht using hu
  exact ⟨x,t,hx,hz,ht⟩

end Erdos677.StepCRT
