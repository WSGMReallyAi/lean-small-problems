module

public import LeanSmallProblems.TopKVoting.SparseSpectrum

/-! # The two sides of the triple threshold, with arbitrary real vote weights -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseScaleRate
open SparseGreedy SparseRegions SparseEdges SparseGraphRate SparseSpectrum

variable {t h b : ℝ}

lemma small_majorant (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    (b + 2*h) * (b - t*b) / (b + h - t*b) ≤
      b + (2*h*b/(b+h)) * (rate t - 1) := by
  have h₁ : 0 < 2-t := by linarith
  have h₂ : 0 < b+h-t*b := by nlinarith
  have he : b + (2*h*b/(b+h)) * (rate t - 1) - (b + 2*h) * (b-t*b)/(b+h-t*b) =
      b*h*t*(h-b)*(1-2*t)/((b+h)*(2-t)*(b+h-t*b)) := by
    set z := b+h-t*b with hz
    have hz₀ : 0 < z := h₂
    unfold rate
    field_simp
    simp only [hz]
    ring
  rw [← sub_nonneg,he]
  have h₃ : 0 ≤ 1-2*t := by linarith
  have h₄ := sub_nonneg.mpr hbh
  positivity

lemma large_majorant (hh : 0 < h) (hbh : h ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    (b + 2*h) * (b - t*(2*b-h)) / (b + h - t*(2*b-h)) ≤
      (b + 2*h)/3 + ((b+2*h)*(2*b-h)/(3*h)) * (rate t - 1) := by
  have h₀ : 0 < 2*b-h := by linarith
  have h₁ : 0 < 2-t := by linarith
  have h₂ : 0 < b+h-t*(2*b-h) := by nlinarith
  have he : (b + 2*h)/3 + ((b+2*h)*(2*b-h)/(3*h)) * (rate t - 1) -
      (b + 2*h) * (b - t*(2*b-h)) / (b+h-t*(2*b-h)) =
      (b-h)*(b+2*h)*(2*b-h)*(2*t-1)^2/(3*h*(2-t)*(b+h-t*(2*b-h))) := by
    set z := b+h-t*(2*b-h) with hz
    have hz₀ : 0 < z := h₂
    unfold rate
    field_simp
    simp only [hz]
    ring
  rw [← sub_nonneg,he]
  have h₃ := sub_nonneg.mpr hbh
  have h₄ := hh.trans_le hbh
  positivity

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ}

theorem small (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h)
    (hW : (∑ i, w i) = b + 2 * h) :
    edges S x ≤ b^2 * (1/2 + 2*h/(b+h) * (constant - 1/2)) := by
  have hp (a d) (had : Disjoint (S a) (S d)) (ha : 0 < x a) (hd : 0 < x d) :
      away S x a + away S x d ≤ b := by
    linarith only [hW,SparseRegions.pair hk hw hx hf hh (by linarith) a d had ha hd]
  convert graph hx hb hp hb.le (show 0 ≤ 2*h*b/(b+h) by positivity) ?_ using 1
  · ring
  intro t ht ht'
  have hu := distribution hk hw hx hf hh (mul_pos ht hb) (by rw [hW]; nlinarith)
  rw [hW,show b + 2*h - 2*h = b by ring,show b + 2*h - h = b+h by ring] at hu
  exact hu.trans (small_majorant hh hb hbh ht ht')

theorem large (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hbh : h ≤ b)
    (hW : (∑ i, w i) = b + 2 * h) :
    edges S x ≤ (2*b-h) * ((b+2*h)/6 + ((b+2*h)*(2*b-h)/(3*h)) * (constant - 1/2)) := by
  have h₀ : 0 < 2*b-h := by linarith
  have hb := hh.trans_le hbh
  have hp (a d) (had : Disjoint (S a) (S d)) (ha : 0 < x a) (hd : 0 < x d) :
      away S x a + away S x d ≤ 2*b-h := by
    have hu := endpoint_pair hk hw hx hf hh (by linarith) a d had ha hd
    unfold SparseDescent.slope at hu
    rw [hW,max_eq_left (by linarith : 0 ≤ b + 2*h - 3*h)] at hu
    linarith only [hu]
  convert graph hx h₀ hp (show 0 ≤ (b+2*h)/3 by positivity)
    (show 0 ≤ (b+2*h)*(2*b-h)/(3*h) by positivity) ?_ using 1
  · ring
  intro t ht ht'
  have hu := distribution hk hw hx hf hh (mul_pos ht h₀) (by rw [hW]; nlinarith)
  rw [hW,show b + 2*h - 2*h = b by ring,show b + 2*h - h = b+h by ring] at hu
  exact hu.trans (large_majorant hh hbh ht ht')

end TopKVoting.SparseScaleRate
