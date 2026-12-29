module

public import LeanSmallProblems.Erdos677.RationalCone

/-!
# 三个有理方向同时命中后，误判层有统一上界

把前两条同余移到第三条所选的格子。两次平移各产生一个小整数，
第三条读出二者的整数组合。模数充分大时，两个整数都必须为零。
-/

@[expose] public section
namespace Erdos677.RationalTriple
open Finset RationalRead Alignment.Sieve

variable {x y k a b c d n q i j : ℕ}

def bound (k a b : ℕ) := (a + b) * (k - 1)

lemma move (hh : hit x y k q a b) (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc y (y + k)) :
    ∃ A : ℤ, A.natAbs ≤ bound k a b ∧
      (a : ℤ) * i - (b : ℤ) * j ≡ A [ZMOD q] := by
  obtain ⟨u,hu,v,hv,h⟩ := hh
  have hi' := mem_Ioc.mp hi
  have hj' := mem_Ioc.mp hj
  have hu' := mem_Ioc.mp hu
  have hv' := mem_Ioc.mp hv
  have hd : (a : ℤ) * u ≡ (b : ℤ) * v [ZMOD q] := by
    simpa only [Nat.cast_mul] using (Int.natCast_modEq_iff.mpr h)
  refine ⟨(a : ℤ) * (i - (u : ℤ)) - (b : ℤ) * (j - (v : ℤ)),?_,?_⟩
  · apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,bound,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  rw [Int.modEq_iff_dvd]
  convert Int.modEq_iff_dvd.mp hd using 1
  ring

lemma unpack {A C : ℤ} (hA : A.natAbs ≤ bound k a b) (hC : C.natAbs < n)
    (hq : n * bound k a b + bound k c d < q) (hC' : C.natAbs ≤ bound k c d)
    (hm : (q : ℤ) ∣ n * A + C) : A = 0 ∧ C = 0 := by
  have he : (n : ℤ) * A + C = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm
    apply (Int.natAbs_add_le _ _).trans_lt
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hA) hC').trans_lt hq
  have hc : C = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (n : ℤ))
    · exact ⟨-A,by linarith⟩
    simpa using hC
  rw [hc,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left (by omega),hc⟩

lemma cancel (det : b * c = a * d + 1) (h : align q a b i j) (h' : align q c d i j) :
    q ∣ i ∧ q ∣ j := by
  unfold align at h h'
  constructor
  · have he : b * c * i ≡ a * d * i [MOD q] := by
      apply Nat.ModEq.trans (b := b * d * j)
      · simpa only [mul_assoc] using h'.mul_left b
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h.symm.mul_left d
    rw [det,add_mul,one_mul] at he
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (a * d * i) (by simpa using he))
  have he : b * c * j ≡ a * d * j [MOD q] := by
    apply Nat.ModEq.trans (b := a * c * i)
    · simpa only [mul_assoc,mul_comm,mul_left_comm] using h.symm.mul_left c
    simpa only [mul_assoc] using h'.mul_left a
  rw [det,add_mul,one_mul] at he
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (a * d * j) (by simpa using he))

theorem large (det : b * c = a * d + 1) (hn : bound k c d < n)
    (hq : n * bound k a b + bound k c d < q)
    (h : hit x y k q a b) (h' : hit x y k q c d)
    (h₃ : hit x y k q (mix a c n) (mix b d n)) : q ∣ common x y k := by
  obtain ⟨i,hi,j,hj,hh⟩ := h₃
  obtain ⟨A,hA,ha⟩ := move h hi hj
  obtain ⟨C,hC,hc⟩ := move h' hi hj
  have hd : (q : ℤ) ∣ n * A + C := by
    apply ((ha.mul_left (n : ℤ)).add hc).dvd_iff.mp
    have hm := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.ModEq.symm hh))
    simp only [mix,Nat.cast_add,Nat.cast_mul] at hm
    convert hm using 1
    ring
  obtain ⟨rfl,rfl⟩ := unpack hA (hC.trans_lt hn) hq hC hd
  have ht (u v : ℕ) (hh' : (u : ℤ) * i - (v : ℤ) * j ≡ 0 [ZMOD q]) :
      align q u v i j := by
    apply Nat.ModEq.symm
    rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
    exact Int.modEq_zero_iff_dvd.mp hh'
  obtain ⟨hi',hj'⟩ := cancel det (ht a b ha) (ht c d hc)
  exact Nat.dvd_gcd (hi'.trans (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2))
    (hj'.trans (dvd_lcmInterval (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2))

end Erdos677.RationalTriple
