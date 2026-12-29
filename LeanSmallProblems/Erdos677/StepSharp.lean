module

public import LeanSmallProblems.Erdos677.StepCost
public import LeanSmallProblems.Erdos677

/-!
# 由相对宽度给出的整列最优阶梯下界

下标 0 到 n，首项 Y。用 B 倍的相对宽度至多 n 来表示宽度限制。
-/

@[expose] public section
namespace Erdos677.StepSharp
open Finset StepCost

variable {n B Y : ℕ} {V b : ℕ → ℕ}

lemma descend (hs : ∀ i, i + 1 < n + 1 → V i < V (i + 1))
    (h : ∀ i < n + 1, V i * b i = Y + i) (hb : ∀ i < n + 1, 2 ≤ b i) :
    ∀ i ≤ n, b n + (n - i) ≤ b i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    have hh := drop (hs i (by omega)) (h i (by omega))
      (h (i + 1) (by omega)) (hb (i + 1) (by omega))
    omega

theorem bound (hn : 0 < n) (hy : 0 < Y)
    (hs : ∀ i, i + 1 < n + 1 → V i < V (i + 1))
    (hw : ∀ i < n + 1, V i < 2 * V 0)
    (hr : B * V n ≤ (B + n) * V 0)
    (h : ∀ i < n + 1, V i * b i = Y + i) :
    (∀ i < n + 1, b i = 1) ∨ ∀ i ≤ n, B + 1 + (n - i) ≤ b i := by
  rcases alternative (Nat.succ_pos n) hy hs hw h with he|⟨hb,_⟩
  · exact Or.inl he
  right
  have hb' (i) (hi : i < n + 1) : 2 ≤ b i := by have := hb i hi; omega
  have hd := descend hs h hb'
  have hl : B < b n := by
    by_contra! hle
    have hg : V 0 ≤ V n := by
      have aux (i) (hi : i ≤ n) : V 0 ≤ V i := by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (ih (by omega)).trans (hs i (by omega)).le
      exact aux n le_rfl
    have h₀ := h 0 (Nat.succ_pos _)
    have ht := h n (Nat.lt_succ_self _)
    have hu := Nat.mul_le_mul_right (V 0) (hd 0 (Nat.zero_le _))
    rw [Nat.sub_zero] at hu
    nlinarith [Nat.mul_le_mul hle hg, Nat.mul_le_mul_left (B - b n) hg,
      show B - b n + b n = B by omega,
      congrArg (· * V 0) (show B - b n + b n = B by omega),
      congrArg (· * V n) (show B - b n + b n = B by omega)]
  exact fun i hi => (Nat.add_le_add_right hl _).trans (hd i hi)

/-- 首项小于 (B+n+1) 倍时，全部整除已经强迫精确相等。 -/
theorem short (hn : 0 < n) (hy : 0 < Y)
    (hs : ∀ i, i + 1 < n + 1 → V i < V (i + 1))
    (hw : ∀ i < n + 1, V i < 2 * V 0)
    (hr : B * V n ≤ (B + n) * V 0)
    (hd : ∀ i < n + 1, V i ∣ Y + i)
    (hc : Y < (B + 1 + n) * V 0) : ∀ i < n + 1, V i = Y + i := by
  let b := fun i => (Y + i) / V i
  have h (i) (hi : i < n + 1) : V i * b i = Y + i := Nat.mul_div_cancel' (hd i hi)
  rcases bound hn hy hs hw hr h with he|he
  · intro i hi
    simpa only [he i hi,mul_one] using h i hi
  have hl := he 0 (Nat.zero_le n)
  rw [Nat.sub_zero] at hl
  have := h 0 (Nat.succ_pos n)
  exfalso
  nlinarith [Nat.mul_le_mul_right (V 0) hl]

lemma reindex (y k : ℕ) : (range k).lcm (fun i => y + 1 + i) = lcmInterval y k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    rw [mem_range] at hi
    exact dvd_lcmInterval (by omega) (by omega)
  · apply Finset.lcm_dvd
    intro i hi
    rw [mem_Ioc] at hi
    have he : i - (y + 1) ∈ range k := mem_range.mpr (by omega)
    exact (show i ∣ y + 1 + (i - (y + 1)) by rw [Nat.add_sub_of_le (by omega)]).trans
      (dvd_lcm (f := fun i => y + 1 + i) he)

theorem collision_iff (hn : 0 < n) (x : ℕ) :
    (∃ y, x + (n + 1) ≤ y ∧ lcmInterval y (n + 1) = lcmInterval x (n + 1)) ↔
    ∃ (V : ℕ → ℕ) (y : ℕ), x + (n + 1) < V 0 ∧
      (range (n + 1)).lcm V = lcmInterval x (n + 1) ∧
      (∀ i, i + 1 < n + 1 → V i < V (i + 1)) ∧
      (∀ i < n + 1, V i < 2 * V 0) ∧ (∀ i < n + 1, V i ∣ y + 1 + i) ∧
      y + 1 < (n + 1 + n) * V 0 := by
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨fun i => y + 1 + i,y,by dsimp; omega,(reindex _ _).trans h,
      fun _ _ => by dsimp; omega,fun _ _ => by dsimp; omega,fun _ _ => dvd_refl _,?_⟩
    simp only [add_zero]
    nlinarith
  · rintro ⟨V,y,hv,he,hs,hw,hd,hc⟩
    have hr : n * V n ≤ (n + n) * V 0 := by
      nlinarith [Nat.mul_le_mul_left n (hw n (Nat.lt_succ_self n)).le]
    have h := short hn (Nat.succ_pos y) hs hw hr hd hc
    have h₀ := h 0 (Nat.succ_pos _)
    refine ⟨y,by omega,?_⟩
    rw [← reindex,← he]
    exact lcm_congr rfl fun i hi => (h i (mem_range.mp hi)).symm

end Erdos677.StepSharp
