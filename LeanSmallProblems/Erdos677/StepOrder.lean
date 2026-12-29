module

public import LeanSmallProblems.Erdos677.StepSharp
public import LeanSmallProblems.Erdos677.StepExact

/-!
# 精确读数、窄宽度与整列补偿倍数的联合取值

只研究有非单位倍数的分支。总模数随实现改变。
-/

@[expose] public section
namespace Erdos677.StepOrder
open Finset StepCost StepExact

variable {b V : ℕ → ℕ} {n p q Y : ℕ}

def ordered (n p q : ℕ) (V : ℕ → ℕ) :=
  (∀ i, i + 1 < n + 1 → V i < V (i + 1)) ∧ q * V n < p * V 0

lemma narrow (hp : p ≤ 2 * q) (ho : ordered n p q V) :
    ∀ i < n + 1, V i < 2 * V 0 := by
  intro i hi
  have hl : V i ≤ V n := by
    have hii : i ≤ n := by omega
    induction hii using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (ho.1 j (by omega)).le.trans (ih (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a := q)
  have := (Nat.mul_le_mul_left q hl).trans_lt ho.2
  nlinarith [Nat.mul_le_mul_right (V 0) hp]

lemma forward (hy : 0 < Y) (hp : p ≤ 2 * q)
    (hne : ¬ ∀ i < n + 1, b i = 1)
    (hv : valid (n + 1) Y V b) (ho : ordered n p q V) :
    (∀ i, i + 1 < n + 1 → b (i + 1) < b i) ∧ q * b 0 < p * b n := by
  have hf (i) (hi : i < n + 1) := (hv i hi).1
  have hh := ((alternative (Nat.succ_pos n) hy ho.1 (narrow hp ho) hf).resolve_left hne).1
  constructor
  · intro i hi
    have := hh (i + 1) hi
    exact drop (ho.1 i hi) (hf i (by omega)) (hf (i + 1) hi) (by omega)
  · have h₁ := hf 0 (Nat.succ_pos n)
    have h₂ := hf n (Nat.lt_succ_self n)
    have hb : 0 < b n := by have := hh n (Nat.lt_succ_self n); omega
    have h₀ : 0 < b 0 := by have := hh 0 (Nat.succ_pos n); omega
    apply Nat.lt_of_mul_lt_mul_right (a := Y)
    calc
      _ ≤ q * b 0 * (Y + n) := Nat.mul_le_mul_left _ (by omega)
      _ = q * V n * (b 0 * b n) := by rw [← h₂]; ring
      _ < p * V 0 * (b 0 * b n) := Nat.mul_lt_mul_of_pos_right ho.2 (Nat.mul_pos h₀ hb)
      _ = p * b n * Y := by rw [add_zero] at h₁; rw [← h₁]; ring

lemma reverse (hy : q * b 0 * n < Y)
    (hb : ∀ i, i + 1 < n + 1 → b (i + 1) < b i)
    (hr : q * b 0 < p * b n) (hv : valid (n + 1) Y V b) : ordered n p q V := by
  constructor
  · intro i hi
    have h₁ := (hv i (by omega)).1
    have h₂ := (hv (i + 1) hi).1
    by_contra! he
    have := Nat.mul_le_mul he (hb i hi).le
    omega
  · have h₁ := (hv 0 (Nat.succ_pos n)).1
    have h₂ := (hv n (Nat.lt_succ_self n)).1
    rw [add_zero] at h₁
    apply Nat.lt_of_mul_lt_mul_right (a := b 0 * b n)
    calc
      _ = q * b 0 * (Y + n) := by rw [← h₂]; ring
      _ < p * b n * Y := by nlinarith [Nat.mul_le_mul_right Y (show q * b 0 + 1 ≤ p * b n from hr)]
      _ = p * V 0 * (b 0 * b n) := by rw [← h₁]; ring

theorem joint (hp : p ≤ 2 * q) (hb : ∀ i < n + 1, 0 < b i)
    (hne : ¬ ∀ i < n + 1, b i = 1) :
    (∀ H, ∃ Y V, H < Y ∧ valid (n + 1) Y V b ∧ ordered n p q V) ↔
    Set.Pairwise (range (n + 1)) (fun i j => (b i).Coprime (b j)) ∧
      (∀ i, i + 1 < n + 1 → b (i + 1) < b i) ∧ q * b 0 < p * b n := by
  constructor
  · intro h
    obtain ⟨Y,V,hy,hv,ho⟩ := h 0
    exact ⟨necessary hy hv,forward hy hp hne hv ho⟩
  · rintro ⟨hc,hs,hr⟩ H
    obtain ⟨Y,V,hy,hv⟩ := realize hb hc (max H (q * b 0 * n))
    exact ⟨Y,V,(le_max_left _ _).trans_lt hy,hv,reverse ((le_max_right _ _).trans_lt hy) hs hr hv⟩

end Erdos677.StepOrder
