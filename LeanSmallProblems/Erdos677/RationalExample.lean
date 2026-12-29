module

public import LeanSmallProblems.Erdos677.RationalBarrier

/-!
# 同时通过全部跨度和一个大公因数格的例族

t = 64m。所构造的 Z 介于 2^m 和 (t+1)·2^m 之间，
带内的最小分母介于 Z/6 和 Z 之间，真实全表大小却失败。
-/

@[expose] public section
namespace Erdos677.RationalExample
open Finset RationalHeight OrderLoss Erdos677.Alignment RationalBarrier

variable {k m Z x y : ℕ}

lemma exponential (hm : 16 ≤ m) : 256 * m ≤ 2 ^ m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma select (hm : 16 ≤ m) :
    ∃ Z, 2 ^ m ∣ Z ∧ 256 * m ≤ Z ∧ 2 ^ m ≤ Z ∧ Z ≤ 2 ^ m * (64 * m + 1) ∧
      64 * m + 1 ∣ Z + 2 := by
  have h : (64 * m + 1).Coprime 2 :=
    RationalRead.unit (r := 1) (s := 32 * m) (by ring)
  obtain ⟨b,hb,hb',hd⟩ := RationalRead.zero (by omega) (h.pow_right m) 2
  have hl := Nat.le_mul_of_pos_right (2 ^ m) hb
  exact ⟨2 ^ m * b,dvd_mul_right _ _,(exponential hm).trans hl,hl,Nat.mul_le_mul_left _ hb',hd⟩

lemma height (_hk : 2 ≤ k) (hm : 4 * k + 16 ≤ m)
    (hZ : Z ≤ 2 ^ m * (64 * m + 1)) (s : Shape k (64 * m) Z x y) :
    y + k ≤ 2 ^ (16 * m) := by
  have hv : 64 * m + 1 ≤ 2 ^ 7 * 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  have hu : k ≤ 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  rw [s.right]
  calc
    _ ≤ (2 ^ 7 * 2 ^ m) * (2 ^ m * (2 ^ 7 * 2 ^ m)) * 2 ^ m :=
      Nat.mul_le_mul (Nat.mul_le_mul hv (hZ.trans (Nat.mul_le_mul_left _ hv))) hu
    _ ≤ _ := by
      simp only [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma excess (_hk : 2 ≤ k) (hm : 4 * k + 16 ≤ m) : 3 * k * 4 ^ k < 2 ^ m := by
  have hh : 3 * k < 2 ^ (2 + k) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := k)
    omega
  calc
    _ < 2 ^ (2 + k) * 4 ^ k := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ ≤ 2 ^ m := by
      rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- D 只是所有跨度允许的共同上界，并不等于真实 G。 -/
theorem joint (hk : 2 ≤ k) (hm : 4 * k + 16 ≤ m) :
    ∃ Z x y D : ℕ, 2 ^ m ≤ Z ∧ Z ≤ 2 ^ m * (64 * m + 1) ∧
      Shape k (64 * m) Z x y ∧ x + k < y ∧
      (∀ u v, 0 < v → band x y k u v → Z ≤ 6 * v) ∧
      (∃ u v, 0 < u ∧ 0 < v ∧ v ≤ Z ∧ band x y k u v ∧
        (64 * m + 1) * k * u = y + k ∧ (64 * m + 1) * k * v = x + k) ∧
      Nat.lcmUpto k ∣ D ∧ prodI y k ≤ D ∧
      (∀ u v H, 0 < v → spans y x k u v H → D ∣ Nat.lcmUpto H) ∧ ¬ budget x y k := by
  obtain ⟨Z,hz,hl,hZ,hu,hd⟩ := select (by omega : 16 ≤ m)
  let x := 64 * m * Z * k - 3 * k
  let y := (64 * m + 1) * Z * k - k
  have hs : Shape k (64 * m) Z x y := by
    refine ⟨by omega,by omega,Nat.sub_add_cancel ?_,Nat.sub_add_cancel ?_⟩
    · exact Nat.mul_le_mul_right _ (by nlinarith : 3 ≤ 64 * m * Z)
    exact Nat.le_mul_of_pos_left _ (by
      have : 0 < Z := by omega
      positivity)
  obtain ⟨u,hu',hy,v,hv,hv',hx,hw⟩ := corner hs (by omega) hd
  refine ⟨Z,x,y,Nat.lcmUpto (16 * m * k),hZ,hu,hs,hs.separated (by omega),
    fun _ _ hv hw => denominator hs (by omega) hv hw,⟨u,v,hu',hv,hv',hw,hy,hx⟩,
    Nat.lcmUpto_dvd_lcmUpto (by nlinarith),?_,?_,missing hs (by omega) hz (excess hk hm)⟩
  · apply le_trans _ (Chebyshev.two_pow_le_lcmUpto (by nlinarith : 7 ≤ 16 * m * k))
    rw [pow_mul,← prod_Ioc_eq_prodI]
    calc
      _ ≤ ∏ _i ∈ Ioc y (y + k), 2 ^ (16 * m) :=
        prod_le_prod (fun _ hi => (mem_Ioc.mp hi).2.trans (height hk hm hu hs))
      _ = _ := by rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left]
  intro a b H hb h
  have := spread hs hk hb h
  exact Nat.lcmUpto_dvd_lcmUpto (by nlinarith)

end Erdos677.RationalExample
