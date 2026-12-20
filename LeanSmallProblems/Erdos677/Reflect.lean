module

public import LeanSmallProblems.Erdos677.Gap

/-!
# Erdős 677 的反对角线

反向配对后每格的和固定。把左段取负，交换间距与中心，在整数上保留长度的奇偶符号。
-/

@[expose] public section
namespace Erdos677.Reflect
open Finset Diagonal Recurrence

def F (m n k A B j : ℕ) : ℤ :=
  err (k : ℤ) (center m n k) ((m : ℤ) - n) ((-1 : ℤ)^k * A) B j

private lemma reverse_block (t : ℕ) (x d : ℤ) :
    block t x d = (-1 : ℤ)^t * block t (-x) (-d) := by
  unfold block
  rw [← prod_range_reflect (fun i : ℕ ↦ x+d-t+1+2*(i : ℤ)) t,
    show (-1 : ℤ)^t = ∏ _i ∈ range t, (-1 : ℤ) by simp,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ t-1), Nat.cast_sub (by omega : 1 ≤ t)]
  push_cast
  ring

theorem last_zero {m n k A B : ℕ} (hm : n + k < m) (he : prodI m k * A = prodI n k * B) :
    F m n k A B k = 0 := by
  let d := (m : ℤ) - n
  let x := center m n k
  have hh := terminal k d (by unfold d; omega) x
  rw [reverse_block k d (-x),neg_neg,at_start k n _ _ (by unfold x center d; ring),
    at_start k m _ _ (by unfold x center d; ring),err] at hh
  have h : (prodI m k : ℤ) * A = (prodI n k : ℤ) * B := by exact_mod_cast he
  have hp : 0 < (prodI n k : ℤ) := by
    rw [← prod_Ioc_eq_prodI]
    exact_mod_cast prod_Ioc_pos n k
  change err (k : ℤ) x d _ _ _ = 0
  unfold err
  apply mul_left_cancel₀ (show (2 : ℤ) ^ k * prodI n k ≠ 0 by positivity)
  linear_combination (A : ℤ) * hh - 2^k * f (k : ℤ) x d k * h

theorem positive {m n k A B : ℕ} (hm : n + k < m) (hab : A < B)
    (he : prodI m k * A = prodI n k * B) {j : ℕ} (hj : j < k) :
    0 < F m n k A B j := by
  refine err_positive (d := center m n k) (x := (m : ℤ)-n) (A := (-1 : ℤ)^k*A) (B := B)
    (by unfold center; omega) (by omega) ?_ (last_zero hm he) hj
  simp only [err,f,mul_one]
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> ring_nf <;> omega

private lemma cancel {S M : ℕ} (hp : 0 < M) (l x y : ℕ)
    (hs : x + y + l + 1 = S) (hd : ∀ i, 0 < i → i ≤ l → y + i ∣ M)
    {A B : ℤ} (he : prodI x l * A = prodI y l * B) :
    (-1 : ℤ)^l * A ≡ B [ZMOD ↑(S / S.gcd M)] := by
  let q := S / S.gcd M
  let v := M / S.gcd M
  have hc : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  induction l generalizing x y A B with
  | zero =>
    simp only [prodI,Nat.cast_one,pow_zero,one_mul] at he ⊢
    rw [he]
  | succ l ih =>
    obtain ⟨z,hz⟩ := hd 1 (by omega) (by omega)
    have hv : S * v = q * M := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right S hp)
      rw [mul_assoc, show v * S.gcd M = M from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        mul_right_comm q,show q * S.gcd M = S from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    have hx : ((x : ℤ)+l+1)*v = (y+1 : ℤ)*(q*z-v) := by
      rw [hz,← hs] at hv
      zify at hv
      linear_combination hv
    have hy : prodI y (l+1) = (y+1) * prodI (y+1) l := by
      rw [add_comm,Diagonal.split,prodI,prodI]
      simp
    have he' : prodI x l * (A * (q*z-(v : ℤ))) = prodI (y+1) l * (B*(v : ℤ)) := by
      rw [hy,prodI] at he
      push_cast at he
      apply mul_left_cancel₀ (show (y+1 : ℤ) ≠ 0 by positivity)
      linear_combination (v : ℤ)*he - (prodI x l : ℤ)*A*hx
    have hh := ih x (y+1) (by omega) (fun i hi hu ↦ by
      rw [add_assoc]; exact hd _ (by omega) (by omega)) he'
    change (-1 : ℤ)^l * _ ≡ _ [ZMOD (q : ℤ)] at hh
    have hm : (q : ℤ)*z-v ≡ -(v : ℤ) [ZMOD (q : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-(z : ℤ),by ring⟩
    have hr : (v : ℤ)*((-1 : ℤ)^(l+1)*A) ≡ v*B [ZMOD (q : ℤ)] := by
      convert ((hm.mul_left A).mul_left ((-1 : ℤ)^l)).symm.trans hh using 1 <;> ring
    rw [Int.modEq_iff_dvd] at hr ⊢
    rw [← mul_sub] at hr
    exact hc.isCoprime.dvd_of_dvd_mul_left hr

private lemma ends {S x y a b k t A B : ℕ} (hs : x + y + (k - t) + 1 = S)
    (he : prodI x (k - t) * (A * prodI b t) = prodI y (k - t) * (B * prodI a t)) :
    (-1 : ℤ)^(k - t) * (A * (prodI b t : ℤ)) ≡ B * (prodI a t : ℤ)
      [ZMOD ↑(residual S y (k - t))] := by
  apply cancel (lcmInterval_pos y (k - t)) (k - t) x y hs
    (fun i hi hu ↦ dvd_lcmInterval (by omega) (by omega))
  exact_mod_cast he

private theorem combine {q x d v w u A B : ℤ} {a b t k : ℕ} (ht : t ≤ k)
    (hv : v ≡ u * block t x d [ZMOD q])
    (hw : w ≡ u * block t x (-d) [ZMOD q])
    (ha : -x + -d ≡ 2 * a + t + 1 [ZMOD q])
    (hb : x + -d ≡ 2 * b + t + 1 [ZMOD q])
    (he : (-1 : ℤ) ^ (k - t) * (A * prodI b t) ≡ B * prodI a t [ZMOD q]) :
    q ∣ B * v - (-1)^k * A * w := by
  rw [reverse_block] at hv
  have hv' := hv.trans (((block_mod t a ha).mul_left ((-1 : ℤ)^t)).mul_left u)
  have hw' := hw.trans ((block_mod t b hb).mul_left u)
  apply Int.modEq_iff_dvd.mp
  apply (hw'.mul_left ((-1)^k*A)).trans
  apply Int.ModEq.trans _ (hv'.mul_left B).symm
  rw [show (-1 : ℤ)^k = (-1 : ℤ)^t * (-1 : ℤ)^(k-t) by
    rw [← pow_add,Nat.add_sub_of_le ht]]
  convert he.mul_left (u * 2 ^ t * (-1)^t) using 1 <;> ring

/-- 和为 X+t 的反对角线约化商。 -/
theorem plus_dvd {m n k A B t j : ℕ} (hm : n + k < m)
    (he : prodI m k * A = prodI n k * B) (ht : t ≤ k) (hj : t ≤ j) :
    (residual (m+n+k+1+t) (n+t) (k-t) : ℤ) ∣ F m n k A B j := by
  let q : ℤ := residual (m+n+k+1+t) (n+t) (k-t)
  let x := (m : ℤ) - n
  have hq : q ∣ center m n k + t := by
    unfold q center; exact_mod_cast residual_dvd (m+n+k+1+t) (n+t) (k-t)
  have hd : center m n k ≡ -(t : ℤ) [ZMOD q] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact hq))
  obtain ⟨u,hu⟩ := proportional t x (by unfold x; omega)
  have h₁ := f_mod hd (k : ℤ) x t
  have h₂ := f_mod hd.neg (k : ℤ) x t
  rw [swap_neg (k : ℤ) t,hu] at h₁
  rw [neg_neg,swap (k : ℤ) t,(show f (t : ℤ) k x t = u * block t x (-(k : ℤ)) by
    simpa only [neg_neg] using hu (-k))] at h₂
  unfold F
  apply propagate _ _ _ hj
  · apply combine (A := A) (B := B) (a := n) (b := m) ht h₁ h₂
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center; omega
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center; omega
    · apply ends (x := m+t) (by omega)
      rw [← Nat.add_sub_of_le ht,Diagonal.split,Diagonal.split n] at he
      linear_combination he
  · rw [sq_sub_sq]
    exact dvd_mul_of_dvd_left hq _
  · intro h
    simpa [q,h] using hq

/-- 和为 X-t 的反对角线约化商。 -/
theorem minus_dvd {m n k A B t j : ℕ} (hm : n + k < m)
    (he : prodI m k * A = prodI n k * B) (ht : t ≤ k) (hj : t ≤ j) :
    (residual (m+n+k+1-t) n (k-t) : ℤ) ∣ F m n k A B j := by
  let q : ℤ := residual (m+n+k+1-t) n (k-t)
  let x := (m : ℤ) - n
  have hq : q ∣ center m n k - t := by
    unfold q center
    rw [← Nat.cast_add,← Nat.cast_add,← Nat.cast_one (R := ℤ),← Nat.cast_add,
      ← Nat.cast_sub (by omega : t ≤ m+n+k+1)]
    exact_mod_cast residual_dvd (m+n+k+1-t) n (k-t)
  have hd : center m n k ≡ t [ZMOD q] := Int.ModEq.symm (Int.modEq_iff_dvd.mpr hq)
  obtain ⟨u,hu⟩ := proportional t x (by unfold x; omega)
  have h₁ := f_mod hd (k : ℤ) x t
  have h₂ := f_mod hd.neg (k : ℤ) x t
  rw [swap (k : ℤ) t,(show f (t : ℤ) k x t = u * block t x (-(k : ℤ)) by
    simpa only [neg_neg] using hu (-k))] at h₁
  rw [swap_neg (k : ℤ) t,hu] at h₂
  unfold F
  apply propagate _ _ _ hj
  · apply combine (A := A) (B := B) (a := n+(k-t)) (b := m+(k-t)) ht h₁
      (by simpa only [neg_neg] using h₂)
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center; omega
    · rw [Int.modEq_iff_dvd]
      convert hq using 1
      unfold x center; omega
    · apply ends (x := m) (by omega)
      rw [← Nat.sub_add_cancel ht,Diagonal.split,Diagonal.split n] at he
      linear_combination he
  · rw [sq_sub_sq]
    exact dvd_mul_of_dvd_right hq _
  · intro h
    simpa [q,h] using hq

end Erdos677.Reflect
