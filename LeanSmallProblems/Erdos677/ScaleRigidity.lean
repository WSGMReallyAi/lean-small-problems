module

public import LeanSmallProblems.Erdos677.BandConic

/-!
# 二次修正界锁定共线候选的尺度

两组候选共用系数和中心分数时，仅凭二次修正后的幂界就能约束
两个左中心的差。此界与逼近参数、模数和高度带的选择无关。
-/

@[expose] public section
namespace Erdos677.RatioGap

variable {m n m' n' k A B g : ℕ}

/-- A 和 B 应取两个周期系数的平方。 -/
def AdjustedBounds (m n k A B : ℕ) : Prop :=
  A * adj m k ^ k ≤ B * adj n k ^ k ∧
  B * (adj n k * (4 * floorSq n k ^ 2)) ^ k ≤
    A * (adj m k * (4 * floorSq n k ^ 2 + (k - 1) ^ 4)) ^ k

theorem adjusted_of_ratio (hk : 0 < k) (hn : n ≤ m)
    (he : prodI m k * A = prodI n k * B) : AdjustedBounds m n k (A ^ 2) (B ^ 2) :=
  adjusted_bounds hk hn he

/-- 两端所用的修正界可以来自不同的逼近参数。 -/
theorem adjusted_cross (hk : 0 < k) (ha : 0 < A)
    (h : AdjustedBounds m n k A B) (h' : AdjustedBounds m' n' k A B) :
    adj m k * adj n' k * (4 * floorSq n' k ^ 2) ≤
      adj m' k * adj n k * (4 * floorSq n' k ^ 2 + (k - 1) ^ 4) := by
  let H := 4 * floorSq n' k ^ 2
  let D := H + (k - 1) ^ 4
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = A * adj m k ^ k * (adj n' k * H) ^ k := by
      rw [mul_assoc (adj m k), mul_pow (adj m k), mul_assoc A]
    _ ≤ B * adj n k ^ k * (adj n' k * H) ^ k := Nat.mul_le_mul_right _ h.1
    _ = B * (adj n' k * H) ^ k * adj n k ^ k := by ring
    _ ≤ A * (adj m' k * D) ^ k * adj n k ^ k := Nat.mul_le_mul_right _ h'.2
    _ = _ := by rw [mul_right_comm (adj m' k), mul_pow _ (adj n k),mul_assoc A]

private lemma slope_growth {X Y X' Y' d : ℕ} (hy : 0 < Y)
    (hx : Y + 2 * k ≤ X) (hd : Y' = Y + d) (he : X' * Y = X * Y') :
    X ^ 2 + Y' ^ 2 + 4 * k * d ≤ X' ^ 2 + Y ^ 2 := by
  subst Y'
  have hw : X + d ≤ X' := by
    apply Nat.le_of_mul_le_mul_right _ hy
    linarith only [he, Nat.mul_le_mul_right d (show Y ≤ X by omega)]
  linarith only [Nat.pow_le_pow_left hw 2, Nat.mul_le_mul_right d hx]

private lemma determinant_growth {X Y X' Y' U V U' V' c d : ℕ}
    (hU : U + c = 3 * X ^ 2) (hV : V + c = 3 * Y ^ 2)
    (hU' : U' + c = 3 * X' ^ 2) (hV' : V' + c = 3 * Y' ^ 2)
    (he : X' * Y = X * Y') (hh : X ^ 2 + Y' ^ 2 + 4 * k * d ≤ X' ^ 2 + Y ^ 2) :
    U' * V + 12 * c * k * d ≤ U * V' := by
  have hc := Nat.mul_le_mul_left c hh
  have hs := congrArg (· ^ 2) he
  zify at hU hV hU' hV' hc hs ⊢
  rw [eq_sub_of_add_eq hU,eq_sub_of_add_eq hV,eq_sub_of_add_eq hU',eq_sub_of_add_eq hV']
  linarith only [hc,hs]

private lemma growth_cost {U V H L D Y : ℕ}
    (h₁ : U + D ≤ V) (h₂ : V * H ≤ U * (H + L))
    (h₃ : 2 * Y ^ 4 ≤ H) (h₄ : U ≤ 144 * Y ^ 4) (hy : 0 < Y) :
    D ≤ 72 * L := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 * Y ^ 4 by positivity)
  linarith only [Nat.mul_le_mul_right H h₁,h₂,Nat.mul_le_mul_left D h₃,
    Nat.mul_le_mul_right L h₄]

theorem scale_gap (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hy : center n k ≤ center n' k) (ht : 2 * (k - 1) ≤ center n' k)
    (hx : center m' k ≤ 4 * center n' k) (ha : 0 < A)
    (h : AdjustedBounds m n k A B) (h' : AdjustedBounds m' n' k A B)
    (he : center m' k * center n k = center m k * center n' k) :
    center n' k ≤ center n k + 6 * k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hy
  have h₀ : 0 < center n k := by unfold center; omega
  have hm₀ : center n k + 2 * k ≤ center m k := by unfold center; omega
  have hh := slope_growth h₀ hm₀ hd he
  have hl := determinant_growth (adj_add m k) (adj_add n k) (adj_add m' k) (adj_add n' k) he hh
  have hb := adjusted_cross (by omega) ha h h'
  have hu : 2 * center n' k ^ 4 ≤ 4 * floorSq n' k ^ 2 := by
    have hi : 3 * center n' k ^ 2 ≤ 4 * floorSq n' k := by
      have hi' : 4 * (k - 1) ^ 2 ≤ center n' k ^ 2 := by
        linarith only [Nat.pow_le_pow_left ht 2]
      unfold floorSq
      omega
    linarith only [Nat.pow_le_pow_left hi 2,Nat.zero_le (center n' k ^ 4)]
  have hv : adj m' k * adj n k ≤ 144 * center n' k ^ 4 := by
    calc
      _ ≤ 3 * (4 * center n' k) ^ 2 * (3 * center n' k ^ 2) := by
        apply Nat.mul_le_mul
        · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2))
        · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 2))
      _ = _ := by ring
  have hg := growth_cost hl hb hu hv (h₀.trans_le hy)
  have hc : (k - 1) ^ 2 ≤ k ^ 2 - 1 := by
    have hh' : k - 1 + 1 = k := by omega
    nlinarith only [congrArg (· ^ 2) hh',Nat.zero_le (k-1),
      Nat.sub_add_cancel (show 1 ≤ k ^ 2 by nlinarith)]
  have hpos : 0 < 12 * (k ^ 2 - 1) * k := by
    have : 0 < k ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
    positivity
  have hg' : d ≤ 6 * k := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hg'' := Nat.mul_le_mul hc (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)
    linarith only [hg,hg'']
  omega

theorem scale_unique (hk : 2 ≤ k) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (ht : 2 * (k - 1) ≤ center n k) (ht' : 2 * (k - 1) ≤ center n' k)
    (hx : center m k ≤ 4 * center n k) (hx' : center m' k ≤ 4 * center n' k)
    (ha : 0 < A) (h : AdjustedBounds m n k A B) (h' : AdjustedBounds m' n' k A B)
    (he : center m' k * center n k = center m k * center n' k)
    (hg : 4 * k ≤ g) (hn : n ≡ n' [MOD g]) : m = m' ∧ n = n' := by
  have hn' : n = n' := by
    rcases lt_trichotomy n n' with hh|hh|hh
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp hn)
      have h₂ := scale_gap hk hm (by unfold center; omega) ht' hx' ha h h' he
      unfold center at h₂
      omega
    · exact hh
    · have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp hn.symm)
      have h₂ := scale_gap hk hm' (by unfold center; omega) ht hx ha h' h he.symm
      unfold center at h₂
      omega
  subst n'
  have hh := Nat.eq_of_mul_eq_mul_right (by unfold center; omega : 0 < center n k) he
  unfold center at hh
  exact ⟨by omega,rfl⟩

/-- 不同尺度的整数点共有同一中心分数时，两个区间的间距也严格增加。 -/
theorem step_growth (hk : 0 < k) (hm : n + k ≤ m) (hn : n < n')
    (he : center m' k * center n k = center m k * center n' k) :
    center m k + center n' k + 2 ≤ center m' k + center n k := by
  have hy : 0 < center n k := by unfold center; omega
  have h₁ : center m k > center n k := by unfold center; omega
  have h₂ : center n' k > center n k := by unfold center; omega
  have ht : center m k + center n' k < center m' k + center n k := by
    apply Nat.lt_of_mul_lt_mul_right (a := center n k)
    zify at h₁ h₂ he ⊢
    linarith only [he, mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  unfold center at ht ⊢
  omega

private lemma scale_cost {U V H X Y c L : ℕ}
    (h₁ : U + 12 * c * 1 * X ≤ V) (h₂ : V * H ≤ U * (H + L))
    (h₃ : 9 * Y ^ 4 ≤ 4 * H) (h₄ : U ≤ 9 * X ^ 2 * Y ^ 2)
    (hx : 0 < X) (hy : 0 < Y) :
    3 * c * Y ^ 2 ≤ X * L := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9 * X * Y ^ 2 by positivity)
  linarith only [Nat.mul_le_mul_right H h₁,h₂,Nat.mul_le_mul_left (3*c*X) h₃,
    Nat.mul_le_mul_right L h₄]

/-- 不需要模数。当同一中心分数对应两个不同起点时，较高的左中心也有显式上界。 -/
theorem scale_height (hk : 2 ≤ k) (hm : n + k ≤ m) (hn : n < n')
    (hx : center m k ≤ 4 * center n k) (ha : 0 < A)
    (h : AdjustedBounds m n k A B) (h' : AdjustedBounds m' n' k A B)
    (he : center m' k * center n k = center m k * center n' k) :
    3 * center n' k ≤ 4 * (k - 1) ^ 2 := by
  by_cases ht : 2 * (k - 1) ≤ center n' k
  swap
  · unfold center at *
    have hK : 2 ≤ k-1 := by omega
    nlinarith only [hK, ht]
  have hy : center n k ≤ center n' k := by unfold center; omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hy
  have hh := step_growth (by omega) hm hn he
  have hdiff : center m k + d + 2 ≤ center m' k := by omega
  have hxy : center n k ≤ center m k := by unfold center; omega
  have hd' : center m k ^ 2 + center n' k ^ 2 + 4 * 1 * center m k ≤
      center m' k ^ 2 + center n k ^ 2 := by
    rw [hd]
    linarith only [Nat.pow_le_pow_left hdiff 2,Nat.mul_le_mul_right d hxy,Nat.zero_le d]
  have hl := determinant_growth (adj_add m k) (adj_add n k) (adj_add m' k) (adj_add n' k) he hd'
  have hb := adjusted_cross (by omega) ha h h'
  have hu : 9 * center n' k ^ 4 ≤ 4 * (4 * floorSq n' k ^ 2) := by
    have hi : 3 * center n' k ^ 2 ≤ 4 * floorSq n' k := by
      have hi' : 4 * (k - 1) ^ 2 ≤ center n' k ^ 2 := by
        linarith only [Nat.pow_le_pow_left ht 2]
      unfold floorSq
      omega
    linarith only [Nat.pow_le_pow_left hi 2]
  have hv : adj m' k * adj n k ≤ 9 * center m k ^ 2 * center n' k ^ 2 := by
    calc
      _ ≤ 3 * center m' k ^ 2 * (3 * center n k ^ 2) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = _ := by linarith only [congrArg (· ^ 2) he]
  have hm₀ : 0 < center m k := by unfold center; omega
  have hn₀ : 0 < center n' k := by unfold center; omega
  have hg := scale_cost hl hb hu hv hm₀ hn₀
  have hc : (k - 1) ^ 2 ≤ k ^ 2 - 1 := by
    have hh' : k - 1 + 1 = k := by omega
    nlinarith only [congrArg (· ^ 2) hh',Nat.zero_le (k-1),
      Nat.sub_add_cancel (show 1 ≤ k ^ 2 by nlinarith)]
  have hpos : 0 < (k - 1) ^ 2 * center n' k := by
    have : 0 < k - 1 := by omega
    positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hx' : center m k ≤ 4 * center n' k := hx.trans (Nat.mul_le_mul_left _ hy)
  linarith only [hg,Nat.mul_le_mul_right (center n' k ^ 2) hc,
    Nat.mul_le_mul_right ((k-1)^4) hx']

end Erdos677.RatioGap
