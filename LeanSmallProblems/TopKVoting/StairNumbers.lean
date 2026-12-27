module

public import LeanSmallProblems.TopKVoting.SparseDenominator

/-! # Scalar bounds for many copies of the alternating two ballots

A group has masses c and 2c, total 1+r. If all groups share the last
odd name, a group can give an extra amount a to that name. The full
real test and the truncated integer tests charge different prices.
-/

@[expose] public section
noncomputable section
namespace TopKVoting.StairNumbers

def r (k : ℕ) : ℝ := 1 / (3 * (k : ℝ) - 1)
def c (k : ℕ) : ℝ := k * r k
def W (k R : ℕ) : ℝ := R * (3 * c k)
def b (k p : ℕ) : ℝ := if p ≤ k then r k else c k / ((k : ℝ) + 1)
def extra (k p : ℕ) (δ : ℝ) : ℝ := min (b k p) (δ / p)
def kept (k p : ℕ) (δ : ℝ) : ℝ := r k - extra k p δ

variable {k p R : ℕ} {δ : ℝ}

lemma rpos (hk : 0 < k) : 0 < r k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact one_div_pos.mpr (by linarith)
lemma cpos (hk : 0 < k) : 0 < c k := mul_pos (by exact_mod_cast hk) (rpos hk)
lemma r_le (hk : 0 < k) : r k ≤ c k :=
  le_mul_of_one_le_left (rpos hk).le (by exact_mod_cast hk)
lemma renorm (hk : 0 < k) : 3 * c k = 1 + r k := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : (3*(k:ℝ)-1)*r k = 1 := mul_one_div_cancel (by linarith)
  unfold c
  linarith only [he]
lemma twoc (hk : 0 < k) : 2 * c k ≤ 1 := by linarith only [r_le hk,renorm hk]
lemma wpos (hk : 0 < k) (hR : 0 < R) : 0 < W k R :=
  mul_pos (by exact_mod_cast hR) (by have := cpos hk; positivity)
lemma bpos (hk : 0 < k) (p) : 0 < b k p := by
  unfold b; split
  · exact rpos hk
  exact div_pos (cpos hk) (by positivity)
lemma b_le (hk : 0 < k) (p) : b k p ≤ r k := by
  unfold b; split
  · exact le_rfl
  rw [div_le_iff₀ (by positivity),c]
  linarith only [rpos hk]
lemma b_mono (hk : 0 < k) {q : ℕ} (hp : p ≤ q) : b k q ≤ b k p := by
  by_cases h : p ≤ k
  · rw [show b k p = r k by simp [b,h]]
    exact b_le hk _
  simp [b,h,show ¬ q ≤ k by omega]
lemma pb (hk : 0 < k) (hp : p ≤ 2 * k) : (p : ℝ) * b k p ≤ 1 := by
  unfold b; split
  · next h =>
      have he : (p:ℝ)*r k ≤ c k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (rpos hk).le
      linarith only [he,twoc hk,cpos hk]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*k by exact_mod_cast hp) (cpos hk).le
  linarith only [he,mul_le_mul_of_nonneg_left (twoc hk) (Nat.cast_nonneg k)]

lemma e0 (hk : 0 < k) (hδ : 0 ≤ δ) (p) : 0 ≤ extra k p δ :=
  le_min (bpos hk p).le (div_nonneg hδ (by positivity))
lemma er (hk : 0 < k) (p) (δ) : extra k p δ ≤ r k :=
  (min_le_left _ _).trans (b_le hk _)
lemma ep (hp : 0 < p) (k) (δ) : extra k p δ * p ≤ δ :=
  (le_div_iff₀ (by exact_mod_cast hp)).mp (min_le_right _ _)
lemma kept0 (hk : 0 < k) (p) (δ) : 0 ≤ kept k p δ := sub_nonneg.mpr (er hk _ _)
lemma kept_le (hk : 0 < k) (hδ : 0 ≤ δ) (p) : kept k p δ ≤ c k :=
  (sub_le_self _ (e0 hk hδ _)).trans (r_le hk)
lemma limit (hk : k < p) (δ) : extra k p δ * ((k : ℝ) + 1) ≤ c k := by
  rw [← le_div_iff₀ (by positivity)]
  exact (min_le_left _ _ : extra k p δ ≤ b k p).trans (by simp [b,not_le.mpr hk])
lemma sum_le (hk : 0 < k) (hkp : k < p) (hδ : 0 ≤ δ) :
    kept k p δ + extra k p δ * k ≤ 2 * c k := by
  linarith only [limit hkp δ,kept_le hk hδ p,e0 hk hδ p]

variable {x L I J d : ℝ}

lemma high (hk : 0 < k) (hp : 0 < p) (hδ : 0 ≤ δ)
    (hL : L ≤ J) (hi : x ≤ I + d) (hj : x ≤ J + d)
    (hd : d ≤ p) (hx : 1 ≤ x - d) :
    kept k p δ * L + (1 - δ + extra k p δ) * x ≤ c k * I + 2 * c k * J + (1 - δ) * d := by
  have h1 := mul_le_mul_of_nonneg_left hL (kept0 hk p δ)
  have h2 := mul_le_mul_of_nonneg_left (show x-d ≤ I by linarith only [hi]) (cpos hk).le
  have h3 := mul_le_mul_of_nonneg_left (show x-d ≤ J by linarith only [hj])
    (show 0 ≤ 2*c k - kept k p δ by linarith only [kept_le hk hδ p,cpos hk])
  have h4 := mul_le_mul_of_nonneg_left hd (e0 hk hδ p)
  have h5 := mul_le_mul_of_nonneg_left hx hδ
  have h6 : 3*c k = 1+extra k p δ+kept k p δ := by rw [renorm hk,kept]; ring
  linarith only [h1,h2,h3,h4,h5,ep hp k δ,congrArg (fun t : ℝ => t*(x-d)) h6]

lemma low (hk : 0 < k) (hkp : k < p) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hL : L ≤ J) (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hs : x ≤ ((k : ℝ) + 1) * I + k * J) (hx : x ≤ d) :
    kept k p δ * L + (1 - δ + extra k p δ) * x ≤ c k * I + 2 * c k * J + (1 - δ) * d := by
  linarith only [mul_le_mul_of_nonneg_left hL (kept0 hk p δ),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1),mul_le_mul_of_nonneg_left hs (e0 hk hδ p),
    mul_le_mul_of_nonneg_right (limit hkp δ) hi, mul_le_mul_of_nonneg_right (sum_le hk hkp hδ) hj]

lemma integral (hk : 0 < k) (hp : 0 < p) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    {x L I J d : ℕ} (hL : (L : ℝ) ≤ J) (hi : (x : ℝ) ≤ (I : ℝ) + d) (hj : (x : ℝ) ≤ (J : ℝ) + d)
    (hs : (x : ℝ) ≤ ((k : ℝ) + 1) * I + k * J) (hd : d ≤ p) :
    kept k p δ * L + (1 - δ + extra k p δ) * x ≤ c k * I + 2 * c k * J + (1 - δ) * d := by
  by_cases hx : d < x
  · exact high hk hp hδ hL hi hj (by exact_mod_cast hd) (by
      rw [le_sub_iff_add_le]; exact_mod_cast (show 1+d ≤ x by omega))
  have hx' : (x:ℝ) ≤ d := by exact_mod_cast le_of_not_gt hx
  by_cases hkp : k < p
  · exact low hk hkp hδ h1 hL (by positivity) (by positivity) hs hx'
  have ha : extra k p δ * x ≤ c k*((I:ℝ)+J) := by
    by_cases hz : I+J = 0
    · have he : (x:ℝ) ≤ 0 := by simpa [show I = 0 by omega,show J = 0 by omega] using hs
      exact (mul_nonpos_of_nonneg_of_nonpos (e0 hk hδ p) he).trans
        (mul_nonneg (cpos hk).le (by positivity))
    have he : (1:ℝ) ≤ (I:ℝ)+J := by exact_mod_cast (show 1 ≤ I+J by omega)
    have ha := mul_le_mul (er hk p δ) (show (x:ℝ) ≤ k by exact_mod_cast (show x ≤ k by omega))
      (Nat.cast_nonneg _) (rpos hk).le
    rw [mul_comm (r k)] at ha
    exact ha.trans (le_mul_of_one_le_right (cpos hk).le he)
  linarith only [ha,mul_le_mul_of_nonneg_left hL (kept0 hk p δ),
    mul_le_mul_of_nonneg_right (kept_le hk hδ p) (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h1)]

lemma real (hk : 0 < k) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hL : L ≤ J) (hi : 0 ≤ I) (hj : 0 ≤ J) (hI : x ≤ I + d) (hJ : x ≤ J + d)
    (hs : x ≤ ((k : ℝ) + 1) * I + k * J) :
    kept k (2 * k) δ * L + (1 - δ + extra k (2 * k) δ) * x ≤
      c k * I + 2 * c k * J + (1 - δ) * d := by
  let m := min I J
  have hm : 0 ≤ m := le_min hi hj
  have hm1 : m ≤ I := min_le_left _ _
  have hm2 : m ≤ J := min_le_right _ _
  have hx : x ≤ d+m := by unfold m; rw [add_min]; exact le_min (by linarith) (by linarith)
  have hkp : k < 2*k := by omega
  have ha : kept k (2*k) δ + (1-δ) + extra k (2*k) δ * (2*k+1:ℝ) ≤ 3*c k := by
    have he := ep (show 0 < 2*k by omega) k δ
    push_cast at he
    unfold kept
    linarith only [he,renorm hk]
  linarith only [mul_le_mul_of_nonneg_left hL (kept0 hk (2*k) δ),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h1),mul_le_mul_of_nonneg_left hs (e0 hk hδ (2*k)),
    mul_le_mul_of_nonneg_right (limit hkp δ) (sub_nonneg.mpr hm1),
    mul_le_mul_of_nonneg_right (sum_le hk hkp hδ) (sub_nonneg.mpr hm2),
    mul_le_mul_of_nonneg_right ha hm]

end TopKVoting.StairNumbers
