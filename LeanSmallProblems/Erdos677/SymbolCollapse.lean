module

public import LeanSmallProblems.Erdos677.SymbolMargins

/-!
# 十字等式横向相乘

沿着本行出现的每一对符号互相抵消。其余项只读边界。
-/

@[expose] public section
namespace Erdos677.SymbolCollapse
open Finset RoughGrid CrossSymbol CrossMatrix CrossCenter SymbolMargins
open scoped NumberTheorySymbols
variable {k m n i D : ℕ} {W : ℕ → ℕ → ℕ}

lemma full (f : ℕ → ℕ) (hi : i ∈ Ioc 0 k) :
    axis k i f = (∏ h ∈ Ioc 0 k, if h = i then 1 else J((i : ℤ) - h | f h)) *
      (∏ h ∈ Ioc 0 k, if h = i then 1 else J((h : ℤ) - i | f i)) := by
  rw [← prod_mul_distrib, ← mul_prod_erase _ _ hi]
  simp only [ite_true, mul_one, one_mul]
  exact prod_congr rfl fun h hh => by simp only [ite_eq_right (mem_erase.mp hh).1, leg]

lemma cancel_pairs (f : ℕ → ℕ) (hu : ∀ h ∈ Ioc 0 k, (f h).Coprime (Nat.lcmUpto k)) :
    (∏ i ∈ Ioc 0 k, axis k i f) = 1 := by
  rw [prod_congr rfl (fun i hi => full f hi), prod_mul_distrib]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i hi => ?_
  rw [← prod_mul_distrib]
  refine prod_eq_one fun h hh => ?_
  by_cases eq : h = i
  · simp [eq]
  rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), ← sq]
  exact off hh (mem_erase.mpr ⟨Ne.symm eq, hi⟩) (hu h hh)

lemma slice (hw : Reads m k W) (hi : i ∈ Ioc 0 k) :
    (∏ j ∈ Ioc 0 k, axis k i (fun h => W h j)) = axis k i (R m k) := by
  unfold axis
  rw [prod_comm]
  refine prod_congr rfl fun h hh => ?_
  obtain ⟨hne, hh⟩ := mem_erase.mp hh
  simp only [leg, prod_mul_distrib, hw h hh _ (diff hi hh (Ne.symm hne)),
    hw i hi _ (diff hh hi hne)]

lemma horizontal (hw : Matches m n k W) (hd : D ∣ Nat.lcmUpto k) (hi : i ∈ Ioc 0 k) :
    (∏ j ∈ Ioc 0 k, lhs k D W i j) = J((D : ℤ) | R m k i) * axis k i (R m k) := by
  have hs : Small k (D : ℤ).natAbs := fun _ ht => ht.of_dvd_right hd
  simp only [lhs, prod_mul_distrib, cancel_pairs _ (hw.1 _ hi), slice hw.2.1 hi, hw.2.1 i hi _ hs,
    mul_one]

lemma other (hk : 2 ≤ k) (hw : Matches m n k W) (hi : i ∈ Ioc 0 k) :
    (∏ j ∈ Ioc 0 k, rhs m n k i j (W i j)) =
    qrSign (R m k i) (total m k) * qrSign (R m k i) (R m k i) *
      J((↑(a m k i) : ℤ) | total m k) * J((↑(smallProd n k) : ℤ) | R m k i) := by
  have q : (∏ j ∈ Ioc 0 k, qrSign (W i j) (W i j)) = qrSign (R m k i) (R m k i) := by
    rw [diagonal (oddR m hk hi), ← hw.2.1 i hi _ (small_one k)]
    exact prod_congr rfl fun j hj => diagonal (odd_of_unit hk (hw.1 _ hi _ hj))
  have qr : (∏ j ∈ Ioc 0 k, qrSign (R m k i) (R n k j)) = qrSign (R m k i) (total m k) := by
    rw [read_qr hk hw (oddR m hk hi), total]
    exact (expand _ _ _ (fun _ hj => oddR n hk hj)).symm
  have hs : Small k (a m k i : ℤ).natAbs := (entry m hi).2.1
  have t : (∏ j ∈ Ioc 0 k, J((↑(a m k i) : ℤ) | R n k j)) =
      J((↑(a m k i) : ℤ) | total m k) := by
    rw [read_total hk hw hs, total, expand _ _ _ (fun _ hj => oddR n hk hj)]
  simp only [rhs, prod_mul_distrib, q]
  rw [smallProd, symbol_prod]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (· * qrSign (R m k i) (R m k i)) qr) t)
    rfl

end Erdos677.SymbolCollapse
