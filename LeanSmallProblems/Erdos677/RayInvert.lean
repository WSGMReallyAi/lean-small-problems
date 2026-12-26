module

public import LeanSmallProblems.Erdos677.RayLower

/-!
# 给定完整比例的全高度反解

把对称配对乘积延拓到不要求中心奇偶性的正整数，再按共同尺度二分。
所有比较只依赖 k、A、B、p、q。尺度上端来自偏移最小公倍数。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {k m n p q g h i A B : ℕ}

def deltaSq (k i : ℕ) := Nat.dist i (k + 1 - i) ^ 2

def stretched (k p g : ℕ) :=
  ∏ i ∈ Ioc 0 k, (p ^ 2 * g ^ 2 - deltaSq k i)

private lemma delta_bound (hi : i ∈ Ioc 0 k) : deltaSq k i ≤ (k - 1) ^ 2 := by
  rw [mem_Ioc] at hi
  exact Nat.pow_le_pow_left (by unfold Nat.dist; omega) _

private lemma factor_eq (m : ℕ) (hi : i ∈ Ioc 0 k) :
    3 * (center m k ^ 2 - deltaSq k i) = adjPair m k i := by
  have ht := Nat.pow_le_pow_left (show k - 1 ≤ center m k by unfold center; omega) 2
  rw [Nat.mul_sub, Nat.sub_eq_iff_eq_add (Nat.mul_le_mul_left _ ((delta_bound hi).trans ht))]
  have hx : center m k = (m + i) + (m + (k + 1 - i)) := by
    rw [mem_Ioc] at hi
    unfold center
    omega
  let d := Nat.dist i (k + 1 - i)
  have hd : m + i + d = m + (k + 1 - i) ∨ m + (k + 1 - i) + d = m + i := by
    unfold d Nat.dist
    omega
  rw [hx, adjPair, deltaSq]
  change _ = _ + 3 * d ^ 2
  rcases hd with he|he <;> rw [← he] <;> ring

theorem stretch_eq (hx : center m k = p * g) :
    3 ^ k * stretched k p g = 12 ^ k * prodI m k ^ 2 := by
  rw [← adjPair_prod, stretched, ← mul_pow, ← hx]
  rw [← show ∏ _i ∈ Ioc 0 k, (3 : ℕ) = 3 ^ k by rw [prod_const, Nat.card_Ioc, Nat.sub_zero]]
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun _ hi ↦ factor_eq m hi)

private lemma factor_strict {P Q G H D : ℕ}
    (hp : Q < P) (hg : G < H) (h : D < Q * G) :
    (P * H - D) * (Q * G - D) ≤ (P * G - D) * (Q * H - D) ∧
    (0 < D → (P * H - D) * (Q * G - D) < (P * G - D) * (Q * H - D)) := by
  have h₁ := h.le.trans (Nat.mul_le_mul_right G hp.le)
  have h₂ := h.le.trans (Nat.mul_le_mul_left Q hg.le)
  have h₃ := h₁.trans (Nat.mul_le_mul_left P hg.le)
  have he : (P * H - D) * (Q * G - D) + D * (P - Q) * (H - G) =
      (P * G - D) * (Q * H - D) := by
    zify [h.le, h₁, h₂, h₃, hp.le, hg.le]
    ring
  rw [← he]
  exact ⟨Nat.le_add_right _ _, fun hd ↦ Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.mul_pos hd (Nat.sub_pos_of_lt hp)) (Nat.sub_pos_of_lt hg))⟩

theorem stretched_strict (hk : 2 ≤ k) (hp : q < p) (hg : g < h) (hy : k - 1 < q * g) :
    stretched k p h * stretched k q g < stretched k p g * stretched k q h := by
  have hp' := Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)
  have hg' := Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)
  have hy' := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
  rw [mul_pow] at hy'
  have hu (i) (hi : i ∈ Ioc 0 k) := factor_strict hp' hg' ((delta_bound hi).trans_lt hy')
  unfold stretched
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_lt_prod₀ _ (fun i hi ↦ (hu i hi).1)
  · have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
    exact ⟨1, hi, (hu 1 hi).2 (Nat.pow_pos (by unfold Nat.dist; omega))⟩
  · intro i hi
    have hf := (delta_bound hi).trans_lt hy'
    exact Nat.mul_pos (Nat.sub_pos_of_lt (hf.trans_le (Nat.mul_le_mul hp'.le hg'.le)))
      (Nat.sub_pos_of_lt hf)

def reached (k A B p q g : ℕ) : Prop :=
  k - 1 < q * g ∧ A ^ 2 * stretched k p g ≤ B ^ 2 * stretched k q g

instance (k A B p q : ℕ) : DecidablePred (reached k A B p q) :=
  fun _ ↦ by unfold reached; infer_instance

def invertedScale (k A B p q : ℕ) :=
  bisect (reached k A B p q) 0 (offsetLcm k ^ 2 * ((B - A) * q ^ (k % 2)))

def invertedPoint (k A B p q : ℕ) :=
  let g := invertedScale k A B p q
  ((p * g - k - 1) / 2, (q * g - k - 1) / 2)

/-- 一旦通过，之后所有尺度均严格通过。 -/
theorem reached_strict (hk : 2 ≤ k) (hp : q < p) (ha : 0 < A) (hg : g < h)
    (hs : reached k A B p q g) :
    A ^ 2 * stretched k p h < B ^ 2 * stretched k q h := by
  apply Nat.lt_of_mul_lt_mul_right (a := stretched k q g)
  linarith only [Nat.mul_lt_mul_of_pos_left (stretched_strict hk hp hg hs.1) (pow_pos ha 2),
    Nat.mul_le_mul_right (stretched k q h) hs.2]

theorem inverted_eq (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    invertedScale k (coef n m k) (coef m n k) p q = g := by
  have hy' : k - 1 < q * g := by rw [← hy]; unfold center; omega
  have hp : q < p := Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega)
  have hu := (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans (universal_scale hk hm he hx hy)
  let A := coef n m k
  let B := coef m n k
  have ht : A ^ 2 * stretched k p g = B ^ 2 * stretched k q g := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ k by positivity)
    rw [mul_left_comm, stretch_eq hx, mul_left_comm (3 ^ k), stretch_eq hy]
    have hw : prodI m k * A = prodI n k * B := (exact_ratio _ _ _).mp he
    rw [mul_left_comm, mul_comm (A ^ 2), ← mul_pow, hw]
    ring
  have ha : 0 < A := coef_pos _ _ _
  have ho : ∀ i j, i ≤ j → reached k A B p q i → reached k A B p q j := by
    intro i j hij hs
    rcases hij.eq_or_lt with rfl|hi
    · exact hs
    · exact ⟨hs.1.trans_le (Nat.mul_le_mul_left _ hij),
        (reached_strict (by omega) hp ha hi hs).le⟩
  have hs : reached k A B p q g := ⟨hy', ht.le⟩
  obtain ⟨hd, hw⟩ := bisect_spec (reached k A B p q) ho 0 _ (by simp [reached]) (ho _ _ hu hs)
  apply le_antisymm (hw _ hs)
  by_contra! h
  exact ht.not_lt (reached_strict (by omega) hp ha h hd)

theorem inverted_point (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    invertedPoint k (coef n m k) (coef m n k) p q = (m, n) := by
  simp only [invertedPoint, inverted_eq hk hm he hx hy, ← hx, ← hy, Prod.mk.injEq]
  unfold center
  omega

end Erdos677.Ray
