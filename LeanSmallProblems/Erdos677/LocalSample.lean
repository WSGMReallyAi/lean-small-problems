module

public import LeanSmallProblems.Erdos677.SlopeProbe

/-!
# 逐格半径与加强的周期同余

左右两项展开只需要各自偏移范围内的分母。
-/

@[expose] public section
namespace Erdos677.Exclusive
open Finset Packets Overlap Readout

def radius (k : ℕ) (z : ℕ × ℕ) :=
  max (max (z.1 - 1) (k - z.1)) (max (z.2 - 1) (k - z.2))

def part (m n k : ℕ) (z : ℕ × ℕ) := Packets.packet m n (radius k z) z

private lemma side {s H x : ℕ} (hb : s ≤ H) {z : ℤ} (hz : (x : ℤ) ∣ z)
    {f : ℕ → ℤ} (h₀ : f 0 = 1)
    (hs : ∀ i, i < s → ((i : ℤ) + 1) * (f (i + 1) - f i) = z * f i) :
    (x : ℤ) ∣ (Nat.lcmUpto H : ℤ) * (f s - 1) := by
  induction s with
  | zero => simp [h₀]
  | succ s ih =>
    have hd : (x : ℤ) ∣ (Nat.lcmUpto H : ℤ) * (f (s + 1) - f s) := by
      have hp : (s : ℤ) + 1 ∣ (Nat.lcmUpto H : ℤ) := by
        exact_mod_cast Cross.upto (Nat.succ_pos s) hb
      apply dvd_trans _ (mul_dvd_mul hp (dvd_refl (f (s + 1) - f s)))
      rw [hs s (Nat.lt_succ_self _)]
      exact dvd_mul_of_dvd_left hz _
    have he := dvd_add hd (ih (by omega) (fun i hi ↦ hs i (by omega)))
    rwa [← mul_add, sub_add_sub_cancel] at he

/-- 左右偏移上界即可给出一阶整除，不必取区间的总长度。 -/
theorem rest {l r H x : ℕ} (hl : l ≤ H) (hr : r ≤ H) (hx : l < x) :
    (x : ℤ) ∣ (Nat.lcmUpto H : ℤ) * (Cross.signedRest x l r - 1) := by
  let f (i : ℕ) : ℤ := (-1) ^ i * (x - 1).choose i
  let g (i : ℕ) : ℤ := (x + i).choose i
  have hf (i) (hi : i < l) : ((i : ℤ) + 1) * (f (i + 1) - f i) = -(x : ℤ) * f i := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (x - 1) i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    push_cast at h
    unfold f
    rw [pow_succ]
    linear_combination - ((-1 : ℤ) ^ i) * h
  have hg (i) (_ : i < r) : ((i : ℤ) + 1) * (g (i + 1) - g i) = (x : ℤ) * g i := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (x + i) i)
    push_cast at h
    unfold g
    rw [← Nat.add_assoc]
    linear_combination - h
  have hu := side hl (dvd_neg.mpr (dvd_refl (x : ℤ))) (by simp [f]) hf
  have hv := side hr (dvd_refl (x : ℤ)) (by simp [g]) hg
  have he : Cross.signedRest x l r = f l * g r := by
    simp [Cross.signedRest, Cross.rest, f, g, mul_assoc]
  rw [he, show f l * g r - 1 = (f l - 1)*g r + (g r - 1) by ring, mul_add, ← mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

private lemma unit_at {k a l g H : ℕ} (hl : l < k) (hl' : l ≤ H)
    (hr : k - l - 1 ≤ H) (hd : g ∣ a + l + 1) :
    let u := g / g.gcd (Nat.lcmUpto H)
    ∃ w : ℤ, coeff k l * base a k = (↑(a + l + 1) : ℤ) * w ∧ w ≡ 1 [ZMOD (u : ℤ)] := by
  let x := a+l+1
  let r := k-l-1
  let L := Nat.lcmUpto H
  let u := g / g.gcd L
  have hk : k = l+r+1 := by unfold r; omega
  have he : coeff k l * base a k = (x : ℤ) * Cross.signedRest x l r := by
    have eq := congrArg (Nat.cast : ℕ → ℤ) (Cross.at_member hk (m := a) (x := x) rfl)
    push_cast at eq
    unfold coeff base Cross.signedRest
    linear_combination (-1 : ℤ)^l * eq
  have hv : (u : ℤ) ∣ Cross.signedRest x l r - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    apply (outside_iff (Nat.lcmUpto_pos H)).mpr
    have h : (g : ℤ) ∣ (L : ℤ) * (Cross.signedRest x l r - 1) := by
      exact dvd_trans (by exact_mod_cast hd : (g : ℤ) ∣ (x : ℤ))
        (rest hl' hr (by unfold x; omega))
    simpa [L,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  exact ⟨_,he,(Int.modEq_iff_dvd.mpr hv).symm⟩

private lemma positive_gcd {k : ℕ} {z : ℕ × ℕ} (m n : ℕ) (hz : z ∈ grid k) :
    0 < (raw m n k z).1.gcd (raw m n k z).2 := by
  obtain ⟨hi,_⟩ := mem_Ioc.mp (mem_product.mp hz).1
  obtain ⟨_,hj⟩ := mem_Ioc.mp (mem_product.mp hz).2
  rw [Int.gcd_eq_natAbs]
  apply Nat.gcd_pos_of_pos_left
  apply Int.natAbs_pos.mpr
  have := Nat.choose_pos (show z.2 - 1 ≤ k - 1 by omega)
  simp only [raw,coeff]
  exact mul_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity)

/-- 精确使用两项的四个偏移上界，模数可保留唯一承载的小素数幂层。 -/
theorem sample {m n k A B : ℕ} {z : ℕ × ℕ} (hz : z ∈ grid k)
    (he : prodI m k * A = prodI n k * B) :
    (A : ℤ) * (point m n k z).1 ≡ B * (point m n k z).2 [ZMOD (part m n k z : ℤ)] := by
  obtain ⟨hi,hi'⟩ := mem_Ioc.mp (mem_product.mp hz).1
  obtain ⟨hj,hj'⟩ := mem_Ioc.mp (mem_product.mp hz).2
  have hx : m + (z.1 - 1) + 1 = m + z.1 := by omega
  have hy : n + (z.2 - 1) + 1 = n + z.2 := by omega
  have dx : cell m n z ∣ m + (z.1 - 1) + 1 := by rw [hx]; exact Nat.gcd_dvd_left _ _
  have dy : cell m n z ∣ n + (z.2 - 1) + 1 := by rw [hy]; exact Nat.gcd_dvd_right _ _
  obtain ⟨v,hv,hv'⟩ := unit_at (H := radius k z)
    (by omega : z.1 - 1 < k) (by unfold radius; omega) (by unfold radius; omega) dx
  obtain ⟨w,hw,hw'⟩ := unit_at (H := radius k z)
    (by omega : z.2 - 1 < k) (by unfold radius; omega) (by unfold radius; omega) dy
  rw [hx] at hv
  rw [hy] at hw
  let P := point m n k z
  let R := raw m n k z
  let r : ℤ := R.1.gcd R.2
  have hr : r ≠ 0 := by unfold r R; exact_mod_cast (positive_gcd m n hz).ne'
  have ha : r * P.1 = R.1 := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hb : r * P.2 = R.2 := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have ht : (A : ℤ) * P.1 * v = B * P.2 * w := by
    apply mul_left_cancel₀ hr
    rw [← mul_assoc,mul_left_comm r,ha,← mul_assoc r,mul_left_comm r,hb]
    simp only [R,raw]
    linear_combination coeff k (z.1 - 1) * coeff k (z.2 - 1) * ratio he -
      (A : ℤ) * coeff k (z.2 - 1) * hv + (B : ℤ) * coeff k (z.1 - 1) * hw
  have h₁ := hv'.mul_left ((A : ℤ) * P.1)
  have h₂ := hw'.mul_left ((B : ℤ) * P.2)
  rw [mul_one,ht] at h₁
  rw [mul_one] at h₂
  exact h₁.symm.trans h₂

end Erdos677.Exclusive
