module

public import LeanSmallProblems.Erdos677.DualPell
public import LeanSmallProblems.Erdos677.Packets

/-!
# 对偶整数在两条中心对角线上的共同整除

以中心平方差为模数，直接导出四次式，不需要约去模数中的 n K²。
-/

@[expose] public section
namespace Erdos677.DualDiagonal
open Packets Finset

def traceValue (C n D K J L T : ℤ) : ℤ :=
  (C - 3 * T) ^ 2 * (n * K ^ 2 - 2 * L * T - 4 * n * D * T ^ 2) +
    J ^ 2 * T ^ 2 * (n + 10 * (C - 3 * T))

variable {C n D K J L X Y u v Q : ℤ}

set_option maxHeartbeats 700000 in
-- 展开四个对偶整数和平方差的商，避免对 n K² 作模除法。
theorem trace_dvd
    (hd : D = u * Q - v ^ 2)
    (hk : K = u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2)
    (hj : J = C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2))
    (hl : L = 5 * J * (u * Y ^ 2 - Q * X ^ 2) +
      n * ((u + Q) * K - 2 * D * (X ^ 2 + Y ^ 2))) :
    X ^ 2 - Y ^ 2 ∣ traceValue C n D K J L (Y ^ 2) := by
  let T := Y ^ 2
  let w := C - 3 * T
  refine ⟨n * w ^ 2 * (4 * v ^ 2 * T - 4 * v * X * Y * Q + Q ^ 2 * (X ^ 2 - T)) +
      3 * Q * T ^ 2 * (n * (J + (u - Q) * w) + 10 * w * J) +
      2 * (5 * J * Q + 2 * n * D) * w ^ 2 * T, ?_⟩
  dsimp only [w, T, traceValue]
  rw [hl, hj, hk, hd]
  ring

/-- L 直接取原来的对偶读数。 -/
theorem dual_trace (C n u v Q X Y : ℤ) :
    let D := u * Q - v ^ 2
    let K := u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2
    let J := C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)
    let R := u * Y - v * X
    let S := v * Y - Q * X
    let L := 5 * J * (R * Y + S * X) + n * (R ^ 2 + S ^ 2 - D * (X ^ 2 + Y ^ 2))
    X ^ 2 - Y ^ 2 ∣ traceValue C n D K J L (Y ^ 2) := by
  intro D K J R S L
  apply trace_dvd (u := u) (Q := Q) (v := v) rfl rfl rfl
  dsimp only [L, R, S, D, K]
  ring

/-- 先作一般八次消元再代入对角线，会额外出现 n K²。 -/
theorem diagonal_factor {a b c U V : ℤ}
    (ha : a = C * n) (hb : b = 5 * C * J + 3 * n * K) (hc : c = 5 * C * J - 3 * n * K)
    (hu : 2 * U = C * L - n * K * J - b * K) (hv : 2 * V = C * L + n * K * J + c * K)
    (x : ℤ) :
    DualPell.resultant a b c D K J L U V x x =
      n * K ^ 2 * traceValue C n D K J L (x ^ 2) := by
  have hi : DualPell.I a c D K U V (x ^ 2) (x ^ 2) =
      n * K * (C * K - (3 * K + J) * x ^ 2) := by
    unfold DualPell.I
    rw [hb] at hu
    rw [hc] at hv
    rw [ha, hc]
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination x ^ 2 * hu - x ^ 2 * hv
  have hz : DualPell.Z b D K J L U (x ^ 2) (x ^ 2) =
      K * ((C - 3 * x ^ 2) * L - n * K * J - 5 * J ^ 2 * x ^ 2) := by
    unfold DualPell.Z
    linear_combination K * hu
  dsimp only [DualPell.resultant]
  rw [hi, hz, ha, hb, hc]
  unfold DualPell.H traceValue
  ring

theorem trace_mod {t T m : ℤ} (h : T ≡ t [ZMOD m]) :
    traceValue C n D K J L T ≡ traceValue C n D K J L t [ZMOD m] := by
  have hw := (h.mul_left 3).sub_left C
  have hb := ((h.mul_left (2 * L)).sub_left (n * K ^ 2)).sub
    ((h.pow 2).mul_left (4 * n * D))
  exact ((hw.pow 2).mul hb).add (((h.pow 2).mul_left (J ^ 2)).mul ((hw.mul_left 10).add_left n))

/-- 整个对角轨道只花一个格值。允许任意子集和两个方向相交。 -/
theorem orbit {m b k : ℕ} {S : Finset (ℕ × ℕ)} {t : ℤ}
    (hs : S ⊆ grid k)
    (he : ∀ z ∈ S, ((k : ℤ) + 1 - 2 * z.1) ^ 2 = t ∧
      ((k : ℤ) + 1 - 2 * z.2) ^ 2 = t)
    (hx : X = 2 * m + (k : ℤ) + 1) (hy : Y = 2 * b + (k : ℤ) + 1)
    (h : X ^ 2 - Y ^ 2 ∣ traceValue C n D K J L (Y ^ 2)) :
    (∏ z ∈ S, packet m b k z) ∣ (traceValue C n D K J L t).natAbs := by
  apply product_dvd le_rfl hs
  intro z hz
  let g : ℤ := packet m b k z
  have hxg : g ∣ (m : ℤ) + z.1 := by
    unfold g
    exact_mod_cast (packet_dvd m b k z).trans (Nat.gcd_dvd_left _ _)
  have hyg : g ∣ (b : ℤ) + z.2 := by
    unfold g
    exact_mod_cast (packet_dvd m b k z).trans (Nat.gcd_dvd_right _ _)
  have hx' : ((k : ℤ) + 1 - 2 * z.1) ≡ X [ZMOD g] := by
    rw [Int.modEq_iff_dvd, hx, show 2 * (m : ℤ) + k + 1 - (k + 1 - 2 * (z.1 : ℤ)) =
      2 * (m + (z.1 : ℤ)) by ring]
    exact dvd_mul_of_dvd_right hxg _
  have hy' : ((k : ℤ) + 1 - 2 * z.2) ≡ Y [ZMOD g] := by
    rw [Int.modEq_iff_dvd, hy, show 2 * (b : ℤ) + k + 1 - (k + 1 - 2 * (z.2 : ℤ)) =
      2 * (b + (z.2 : ℤ)) by ring]
    exact dvd_mul_of_dvd_right hyg _
  have ht : t ≡ X ^ 2 [ZMOD g] := (he z hz).1 ▸ hx'.pow 2
  have ht' : t ≡ Y ^ 2 [ZMOD g] := (he z hz).2 ▸ hy'.pow 2
  have hg := (Int.modEq_iff_dvd.mp (ht'.symm.trans ht)).trans h
  have hg' := Int.modEq_iff_dvd.mp
    (trace_mod (C := C) (n := n) (D := D) (K := K) (J := J) (L := L) ht'.symm)
  have hd : g ∣ traceValue C n D K J L t := by
    simpa using dvd_add hg' hg
  simpa [g] using Int.natAbs_dvd_natAbs.mpr hd

/-- 对非零格值可用大小界，零值则改用沿原曲线的首个非零系数。 -/
theorem cost {ι : Type*} (s : Finset ι) (W t : ι → ℕ) {B E h R : ℕ}
    (hpos : 0 < B) (hE : 0 < E) (hs : ∀ i ∈ s, t i ≤ B)
    (hd : ∀ i ∈ s, W i ∣ t i) (hz : ∀ i ∈ s, t i = 0 → W i ≤ E)
    (hr : (s.filter (fun i ↦ t i = 0)).card ≤ R)
    (hh : h ≤ ∏ i ∈ s, W i) : h ≤ B ^ s.card * E ^ R := by
  classical
  apply hh.trans
  calc
    _ ≤ ∏ i ∈ s, B * (if t i = 0 then E else 1) := by
      apply prod_le_prod
      intro i hi
      by_cases ht : t i = 0
      · rw [ite_eq_left ht]
        exact (hz i hi ht).trans (Nat.le_mul_of_pos_left E hpos)
      · rw [ite_eq_right ht, mul_one]
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (hd i hi)).trans (hs i hi)
    _ = B ^ s.card * E ^ (s.filter (fun i ↦ t i = 0)).card := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hE hr)

end Erdos677.DualDiagonal
