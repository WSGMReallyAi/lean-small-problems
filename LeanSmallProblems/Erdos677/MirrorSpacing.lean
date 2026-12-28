module

public import LeanSmallProblems.Erdos677.MirrorFamily

/-!
# 两个固定形状处在同一二次分量上时的步长限制

把两边正半径从小到大配对。若 a² = D b²+C，且正有理数 D 非平方，
就不能有两个不同的起始半径对做同样的正向平移后仍落在这条曲线上。
-/

@[expose] public section
namespace Erdos677.MirrorSpacing
open Finset

variable {D C a b c d h j : ℚ}

def onCurve (D C a b : ℚ) := a^2 = D*b^2+C

theorem invariant (ha : onCurve D C a b) (ht : onCurve D C (a + h) (b + j)) :
    D*(D*j^2-h^2)*(2*b+j)^2 = h^2*(4*C+D*j^2-h^2) := by
  unfold onCurve at *
  have he : h*(2*a+h) = D*j*(2*b+j) := by linear_combination ht - ha
  have hf : (2*a+h)^2 - D*(2*b+j)^2 = 4*C+D*j^2-h^2 := by
    linear_combination 2 * ht + 2 * ha
  linear_combination h^2 * hf - (h*(2*a+h)+D*j*(2*b+j)) * he

theorem different (hd : 0 < D) (hs : ¬IsSquare D) (hb : 0 < b) (hl : b < d)
    (hj : 0 < j) (ha : onCurve D C a b) (hc : onCurve D C c d)
    (hat : onCurve D C (a + h) (b + j)) (hct : onCurve D C (c + h) (d + j)) : False := by
  have hne : D*j^2-h^2 ≠ 0 := by
    intro he
    apply hs
    rw [isSquare_iff_exists_sq]
    exact ⟨h/j,by rw [div_pow,eq_div_iff (by positivity : j^2 ≠ 0)]; exact sub_eq_zero.mp he⟩
  have ht := mul_left_cancel₀ (mul_ne_zero hd.ne' hne)
    ((invariant ha hat).trans (invariant hc hct).symm)
  have hlt : (2*b+j)^2 < (2*d+j)^2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  exact hlt.ne ht

theorem one {ι : Type*} {s : Finset ι} {x y : ι → ℚ}
    (hd : 0 < D) (hs : ¬IsSquare D) (hj : 0 < j)
    (hy : ∀ i ∈ s, 0 < y i) (hi : Set.InjOn y (↑s : Set ι))
    (hp : ∀ i ∈ s, onCurve D C (x i) (y i))
    (ht : ∀ i ∈ s, onCurve D C (x i + h) (y i + j)) : #s ≤ 1 := by
  apply card_le_one.mpr
  intro i h₁ k h₂
  apply hi h₁ h₂
  rcases lt_trichotomy (y i) (y k) with he|he|he
  · exact (different hd hs (hy i h₁) he hj (hp i h₁) (hp k h₂) (ht i h₁) (ht k h₂)).elim
  · exact he
  · exact (different hd hs (hy k h₂) he hj (hp k h₂) (hp i h₁) (ht k h₂) (ht i h₁)).elim

theorem holes {ι : Type*} {s : Finset ι} {x y : ι → ℚ} {A B : ι → ℕ}
    (hd : 0 < D) (hs : ¬IsSquare D)
    (hy : ∀ i ∈ s, 0 < y i) (hi : Set.InjOn y (↑s : Set ι))
    (hp : ∀ i ∈ s, onCurve D C (x i) (y i))
    (ha : ∀ i ∈ s, 1 ≤ A i) (hb : ∀ i ∈ s, 1 ≤ B i)
    (ht : ∀ i ∈ s, onCurve D C (x i + A i) (y i + B i)) :
    #s ≤ 1 + ∑ i ∈ s, (A i + B i - 2) := by
  let f := fun i => A i = 1 ∧ B i = 1
  have h₀ : #(s.filter f) ≤ 1 := by
    apply one (x := x) (y := y) (C := C) (h := 1) hd hs (show (0 : ℚ) < 1 by norm_num)
      (fun i h => hy i (mem_filter.mp h).1)
      (hi.mono (show (↑(s.filter f) : Set ι) ⊆ ↑s from fun _ h => (mem_filter.mp h).1))
      (fun i h => hp i (mem_filter.mp h).1)
    intro i h
    obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp h
    simpa only [h₁,h₂,Nat.cast_one] using ht i hm
  calc
    #s = ∑ _ ∈ s, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ s, ((if f i then 1 else 0) + (A i+B i-2)) := by
      apply sum_le_sum
      intro i h
      have := ha i h
      have := hb i h
      unfold f
      split <;> omega
    _ = #(s.filter f) + ∑ i ∈ s, (A i+B i-2) := by rw [sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add_right h₀ _

end Erdos677.MirrorSpacing
