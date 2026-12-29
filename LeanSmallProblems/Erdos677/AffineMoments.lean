module

public import LeanSmallProblems.Erdos677.CoverLift

/-!
# 同一平移量下的两个幂和

总和为一次式。用它消去全部坐标中的共同参数，剩下一个非负整数，
可由原斜率和原截距估计，精度不依赖证人的高度。
-/

@[expose] public section
namespace Erdos677.AffineMoments
open Finset

variable {ι : Type*} {I : Finset ι} {b l : ι → ℕ} {Q t B : ℕ}

def shift (b l : ι → ℕ) (t : ℕ) (i : ι) := b i + l i * t

def squareSum (I : Finset ι) (b : ι → ℕ) := ∑ i ∈ I, (b i) ^ 2

def passes (Q : ℕ) (I : Finset ι) (b : ι → ℕ) :=
  Q ∣ ∑ i ∈ I, b i ∧ Q ∣ squareSum I b

def residual (I : Finset ι) (b l : ι → ℕ) (i : ι) : ℤ :=
  (↑(∑ j ∈ I, l j) : ℤ) * b i - (↑(∑ j ∈ I, b j) : ℤ) * l i

def energy (I : Finset ι) (b l : ι → ℕ) : ℤ :=
  ∑ i ∈ I, residual I b l i ^ 2

theorem invariant (I : Finset ι) (b l : ι → ℕ) (t : ℕ) :
    energy I (shift b l t) l = energy I b l := by
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [residual, shift, sum_add_distrib, ← sum_mul, Nat.cast_add, Nat.cast_mul]
  ring

lemma divides (h : passes Q I b) : (Q : ℤ) ∣ energy I b l := by
  let D : ℤ := ↑(∑ j ∈ I, l j)
  let S : ℤ := ↑(∑ j ∈ I, b j)
  have he : energy I b l = D ^ 2 * (squareSum I b : ℤ) +
      S * ∑ i ∈ I, ((l i : ℤ) ^ 2 * S - 2 * D * b i * l i) := by
    simp only [energy, squareSum, Nat.cast_sum, Nat.cast_pow, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (D * b i - S * l i) ^ 2 = _
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h.2) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h.1) _)

lemma cap (hb : ∀ i ∈ I, b i ≤ B) (hl : ∀ i ∈ I, l i ≤ B) :
    energy I b l ≤ (↑(I.card ^ 3 * B ^ 4) : ℤ) := by
  let U : ℤ := ↑(I.card * B * B)
  have hs (f g : ι → ℕ) (hf : ∀ i ∈ I, f i ≤ B) (i : ι) (hg : g i ≤ B) :
      (↑(∑ j ∈ I, f j) : ℤ) * g i ≤ U := by
    have ht : ∑ j ∈ I, f j ≤ I.card * B := by
      simpa using sum_le_sum (s := I) (g := fun _ => B) hf
    unfold U
    exact_mod_cast Nat.mul_le_mul ht hg
  calc
    _ ≤ ∑ _i ∈ I, U ^ 2 := by
      apply sum_le_sum
      intro i hi
      have h₁ := hs l b hl i (hb i hi)
      have h₂ := hs b l hb i (hl i hi)
      have hu : -U ≤ residual I b l i := by
        unfold residual
        linarith only [h₂,
          mul_nonneg (Int.natCast_nonneg (∑ j ∈ I, l j)) (Int.natCast_nonneg (b i))]
      have hv : residual I b l i ≤ U := by
        unfold residual
        linarith only [h₁,
          mul_nonneg (Int.natCast_nonneg (∑ j ∈ I, b j)) (Int.natCast_nonneg (l i))]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, U, Nat.cast_mul, Nat.cast_pow]
      ring

theorem parallel_of_pass (hb : ∀ i ∈ I, b i ≤ B) (hl : ∀ i ∈ I, l i ≤ B)
    (hQ : I.card ^ 3 * B ^ 4 < Q) (h : passes Q I (shift b l t)) :
    ∀ i ∈ I, (∑ j ∈ I, l j) * b i = (∑ j ∈ I, b j) * l i := by
  have hd := divides (l := l) h
  rw [invariant] at hd
  have hn : 0 ≤ energy I b l := sum_nonneg fun _ _ => sq_nonneg _
  have he : energy I b l = 0 := by
    by_contra he
    have hl' : (Q : ℤ) ≤ energy I b l := Int.le_of_dvd (lt_of_le_of_ne hn (Ne.symm he)) hd
    exact (lt_of_le_of_lt (cap hb hl) (show (↑(I.card ^ 3 * B ^ 4) : ℤ) < Q by
      exact_mod_cast hQ)).not_ge hl'
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (residual I b l i))).mp he i hi
  have hv := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact_mod_cast hv

end Erdos677.AffineMoments
