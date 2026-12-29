module

public import LeanSmallProblems.Erdos677.RationalTriple

/-!
# 将两条轴向检查的公共放大因子消去

先由行列式为一的两条同余读出每个格子的有界代表。
另两次命中可以在不同格子发生。
-/

@[expose] public section
namespace Erdos677.RationalCross
open Finset RationalRead RationalTriple Alignment.Sieve

variable {x y k a b c d i j q w N M : ℕ}

def size (k a b c d : ℕ) :=
  (a + b + c + d + 1) * (bound k a b + bound k c d)

lemma rep (det : b * c = a * d + 1) (h : hit x y k q a b) (h' : hit x y k q c d)
    (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc y (y + k)) :
    ∃ I J : ℤ, I.natAbs ≤ size k a b c d ∧ J.natAbs ≤ size k a b c d ∧
      ((a : ℤ) * I - b * J).natAbs ≤ size k a b c d ∧
      ((c : ℤ) * I - d * J).natAbs ≤ size k a b c d ∧
      (i : ℤ) ≡ I [ZMOD q] ∧ (j : ℤ) ≡ J [ZMOD q] := by
  obtain ⟨A,hA,ha⟩ := move h hi hj
  obtain ⟨C,hC,hc⟩ := move h' hi hj
  have hd : (b : ℤ) * c = a * (d : ℤ) + 1 := by exact_mod_cast det
  have hf : bound k a b + bound k c d ≤ size k a b c d := Nat.le_mul_of_pos_left _ (by omega)
  have small (u v : ℕ) (hu : u ≤ a + b + c + d + 1) (hv : v ≤ a + b + c + d + 1) :
      ((u : ℤ) * C - v * A).natAbs ≤ size k a b c d := by
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      size,add_comm (bound k a b),mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul hu hC) (Nat.mul_le_mul hv hA)
  refine ⟨(b : ℤ) * C - d * A,(a : ℤ) * C - c * A,small _ _ (by omega) (by omega),
    small _ _ (by omega) (by omega),?_,?_,?_,?_⟩
  · convert (hA.trans (by omega : bound k a b ≤ size k a b c d)) using 2
    linear_combination A * hd
  · convert (hC.trans (by omega : bound k c d ≤ size k a b c d)) using 2
    linear_combination C * hd
  · convert (hc.mul_left (b : ℤ)).sub (ha.mul_left (d : ℤ)) using 1
    linear_combination - (i : ℤ) * hd
  · convert (hc.mul_left (a : ℤ)).sub (ha.mul_left (c : ℤ)) using 1
    linear_combination - (j : ℤ) * hd

def threshold (M N : ℕ) := N * (M * M) + M * M + M

lemma eliminate {U W A C : ℤ} (hu : U.natAbs ≤ M) (hw : W.natAbs ≤ M)
    (ha : A.natAbs ≤ M) (hc : C.natAbs ≤ M)
    (hn : N.Prime ∧ M < N) (hq : threshold M N < q)
    (h₁ : (q : ℤ) ∣ w * A + U) (h₂ : (q : ℤ) ∣ (N : ℤ) * w * C - W) :
    (U = 0 ∧ W = 0) ∨ (U = 0 ∧ A = 0) ∨ (W = 0 ∧ C = 0) := by
  unfold threshold at hq
  have he : (q : ℤ) ∣ N * (U * C) + W * A := by
    convert dvd_sub (dvd_mul_of_dvd_right h₁ ((N : ℤ) * C)) (dvd_mul_of_dvd_right h₂ A) using 1
    ring
  have hz : (N : ℤ) * (U * C) + W * A = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
    apply (Int.natAbs_add_le _ _).trans_lt
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hc))
      (Nat.mul_le_mul hw ha)).trans_lt (by omega)
  have hwa : W * A = 0 := by
    have hdiv : (N : ℤ) ∣ W * A := ⟨-(U * C),by linarith⟩
    rw [Int.natCast_dvd,Int.natAbs_mul] at hdiv
    rcases hn.1.dvd_mul.mp hdiv with hd|hd
    · rw [show W = 0 from Int.natAbs_eq_zero.mp
        (Nat.eq_zero_of_dvd_of_lt hd (hw.trans_lt hn.2)),zero_mul]
    rw [show A = 0 from Int.natAbs_eq_zero.mp
      (Nat.eq_zero_of_dvd_of_lt hd (ha.trans_lt hn.2)),mul_zero]
  rw [hwa,add_zero] at hz
  have huc := (mul_eq_zero.mp hz).resolve_left (by omega)
  rcases mul_eq_zero.mp huc with h|h
  · rcases mul_eq_zero.mp hwa with h'|h'
    · exact Or.inl ⟨h,h'⟩
    exact Or.inr (Or.inl ⟨h,h'⟩)
  rw [h,mul_zero,zero_sub,dvd_neg] at h₂
  exact Or.inr (Or.inr ⟨Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₂ (by omega),h⟩)

lemma shift {u v : ℕ} {I J : ℤ} (hi : (i : ℤ) ≡ I [ZMOD q]) (hj : (j : ℤ) ≡ J [ZMOD q])
    (h : align q u v i j) : (q : ℤ) ∣ (u : ℤ) * I - v * J := by
  have he : (u : ℤ) * i ≡ (v : ℤ) * j [ZMOD q] :=
    by simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr h
  exact Int.modEq_iff_dvd.mp ((hj.mul_left (v : ℤ)).symm.trans
    (he.symm.trans (hi.mul_left (u : ℤ))))

lemma factor {I : ℤ} (hi : (i : ℤ) ≡ I [ZMOD q]) (he : I = 0)
    (hi' : i ∈ Ioc x (x + k)) : q ∣ lcmInterval x k := by
  subst I
  exact (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hi)).trans
    (dvd_lcmInterval (mem_Ioc.mp hi').1 (mem_Ioc.mp hi').2)

theorem large (hb : 0 < b) (hc : 0 < c) (det : b * c = a * d + 1)
    (hn : N.Prime ∧ size k a b c d < N) (hq : threshold (size k a b c d) N < q)
    (h : hit x y k q a b) (h' : hit x y k q c d)
    (h₁ : hit x y k q (a * w + 1) (b * w))
    (h₂ : hit x y k q (c * (N * w)) (d * (N * w) + 1)) :
    q ∣ common x y k := by
  obtain ⟨i,hi,j,hj,hij⟩ := h₁
  obtain ⟨r,hr,s,hs,hrs⟩ := h₂
  obtain ⟨I,J,hI,_,hA,_,hᵢ,hⱼ⟩ := rep det h h' hi hj
  obtain ⟨R,S,_,hS,_,hC,hᵣ,hₛ⟩ := rep det h h' hr hs
  have he := eliminate (w := w) hI hS hA hC hn hq (by
    convert shift hᵢ hⱼ hij using 1
    push_cast
    ring) (by
    convert shift hᵣ hₛ hrs using 1
    push_cast
    ring)
  rcases he with ⟨hi₀,hs₀⟩ | ⟨hi₀,hA₀⟩ | ⟨hs₀,hC₀⟩
  · exact Nat.dvd_gcd (factor hᵢ hi₀ hi) (factor hₛ hs₀ hs)
  · rw [hi₀,mul_zero,zero_sub,neg_eq_zero] at hA₀
    exact Nat.dvd_gcd (factor hᵢ hi₀ hi)
      (factor hⱼ ((mul_eq_zero.mp hA₀).resolve_left (by omega)) hj)
  rw [hs₀,mul_zero,sub_zero] at hC₀
  exact Nat.dvd_gcd (factor hᵣ ((mul_eq_zero.mp hC₀).resolve_left (by omega)) hr)
    (factor hₛ hs₀ hs)

end Erdos677.RationalCross
