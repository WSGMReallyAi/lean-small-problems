module

public import Mathlib

/-!
# 共享晚起点时两行的整数间隔
-/

@[expose] public section
namespace Erdos677.RowPairGap

variable {x y i j u v s t B : ℤ} {L E : ℝ}

noncomputable def drift (L : ℝ) (x y i u : ℤ) : ℝ :=
  y + (u : ℝ) - L * (x + (i : ℝ))

lemma expand (ha : 0 < x + i) (hq : B * ((y + u) * (y + v)) = (x + i) * j) (L : ℝ) :
    (j : ℝ) = B * (L ^ 2 * x + 2 * L * (y - L * x) + L * (u + (v : ℝ)) - i * L ^ 2) +
      B * (drift L x y i u * drift L x y i v) / (x + (i : ℝ)) := by
  have hx : (0 : ℝ) < x + (i : ℝ) := by exact_mod_cast ha
  have he : (B : ℝ) * ((y + (u : ℝ)) * (y + (v : ℝ))) = (x + (i : ℝ)) * j :=
    by exact_mod_cast hq
  unfold drift
  field_simp
  linear_combination -he

lemma tail {a b c : ℝ} (ha : |a| ≤ E) (hb : |b| ≤ E) (hc : 0 < c) :
    |a * b / c| ≤ E ^ 2 / c := by
  rw [abs_div,abs_mul,abs_of_pos hc,sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) hc.le

theorem two (hB : 0 < B) (hi : 0 < x + i) (hj : 0 < x + j)
    (h₁ : x + i ∣ B * ((y + u) * (y + v))) (h₂ : x + j ∣ B * ((y + s) * (y + t)))
    (hu : |drift L x y i u| ≤ E) (hv : |drift L x y i v| ≤ E)
    (hs : |drift L x y j s| ≤ E) (ht : |drift L x y j t| ≤ E) :
    ∃ z : ℤ, |B * ((j - (i : ℝ)) * L ^ 2 + (u + (v : ℝ) - s - t) * L) - z| ≤
      B * E ^ 2 * (1 / (x + (i : ℝ)) + 1 / (x + (j : ℝ))) := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have hi' : (0 : ℝ) < x + (i : ℝ) := by exact_mod_cast hi
  have hj' : (0 : ℝ) < x + (j : ℝ) := by exact_mod_cast hj
  have hp : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨a - b,?_⟩
  rw [Int.cast_sub,expand hi ha L,expand hj hb L]
  let r := drift L x y i u * drift L x y i v / (x + (i : ℝ))
  let w := drift L x y j s * drift L x y j t / (x + (j : ℝ))
  have he : |(B : ℝ) * (w - r)| ≤
      B * E ^ 2 * (1 / (x + (i : ℝ)) + 1 / (x + (j : ℝ))) := by
    rw [abs_mul,abs_of_pos hp]
    have hh := (abs_sub w r).trans (add_le_add (tail hs ht hj') (tail hu hv hi'))
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans
    exact le_of_eq (by ring)
  convert he using 2
  unfold r w
  ring

end Erdos677.RowPairGap
