module

public import LeanSmallProblems.Erdos677.ShiftShadow
public import LeanSmallProblems.Erdos677.ShiftMirror

/-!
# 反射位置能否同时通过全部有限精度的检验

先固定 a,b,k，故间距 d 也已固定。观测中只假定 n 的剩余类和最小公倍数同余。
当且仅当 k 为偶数且两个原段同值时，任意高度下限都能实现。
-/

@[expose] public section
namespace Erdos677.ShiftAnchor
open Finset Period ShiftShadow ShiftPeak MirrorCost

variable {a b k n d q p x y : ℕ}

def follows (a k d : ℕ) :=
  ∀ q : ℕ, 0 < q → ∀ H : ℕ, ∃ n, H ≤ n ∧ q ∣ n + a + k + 1 ∧
    lcmInterval n k ≡ lcmInterval (n + d) k [MOD q]

theorem modulus (a b k q : ℕ) : q ∣ precision a b k q :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

theorem necessary (hk : 0 < k) (hd : d = a + b + k + 1) (hf : follows a k d) :
    (-1 : ℤ) ^ k * (lcmInterval a k : ℕ) = (lcmInterval b k : ℕ) := by
  let e : ℤ := (lcmInterval b k : ℕ) - (-1 : ℤ) ^ k * (lcmInterval a k : ℕ)
  have hall (q : ℕ) (hq : 0 < q) : q ∣ e.natAbs := by
    obtain ⟨n,hn,hm,ht⟩ := hf (precision a b k q) (pos a b k hq) (a + 1)
    obtain ⟨_,_,hl,hr⟩ := reads hk hd hn hm
    have hu := (ht.of_dvd (modulus a b k q)).trans hr
    exact Int.natCast_dvd.mp (hl.symm.trans (Int.natCast_modEq_iff.mpr hu)).dvd
  have hz : e.natAbs = 0 := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < e.natAbs) (hall (e.natAbs + 1) (by omega))
    omega
  exact (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz : e = 0)).symm

theorem criterion (hk : 0 < k) (hd : d = a + b + k + 1) :
    follows a k d ↔ Even k ∧ lcmInterval a k = lcmInterval b k := by
  constructor
  · intro h
    have ht := necessary hk hd h
    rcases Nat.even_or_odd k with he|ho
    · rw [he.neg_one_pow,one_mul] at ht
      exact ⟨he,by exact_mod_cast ht⟩
    rw [ho.neg_one_pow,neg_one_mul] at ht
    have := lcmInterval_pos a k
    have := lcmInterval_pos b k
    omega
  · rintro ⟨he,hab⟩ q hq H
    obtain ⟨n,hn,ha,h⟩ := ShiftShadow.choose a b k H hq
    obtain ⟨_,_,hl,hr⟩ := reads hk hd ha h
    rw [he.neg_one_pow,one_mul,hab] at hl
    exact ⟨n,hn,(modulus a b k q).trans h,(Int.natCast_modEq_iff.mp hl).trans hr.symm⟩

theorem exponents (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) (hd : p ∣ q)
    (h : x ≡ y [MOD y * q]) : x.factorization p = y.factorization p := by
  have h₀ := h.of_dvd (dvd_mul_right y q)
  have h₁ : y ∣ x := Nat.modEq_zero_iff_dvd.mp (h₀.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  obtain ⟨u,rfl⟩ := h₁
  have hh : u ≡ 1 [MOD q] := Nat.ModEq.mul_left_cancel' hy.ne' (by simpa using h)
  have hu : ¬p ∣ u := fun hv => hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
    ((hh.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hv)))
  rw [Nat.factorization_mul hy.ne' (by rintro rfl; simp at hx),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu,add_zero]

theorem all (hk : 0 < k) (he : Even k) (hd : d = a + b + k + 1)
    (hc : lcmInterval a k = lcmInterval b k) (hq : 0 < q) (H : ℕ) :
    ∃ n, H ≤ n ∧ q ∣ n + a + k + 1 ∧
      loss n k = loss a k ∧ loss (n + d) k = loss b k ∧
      lcmInterval n k ≡ lcmInterval a k [MOD lcmInterval a k * q] ∧
      lcmInterval (n + d) k ≡ lcmInterval a k [MOD lcmInterval a k * q] ∧
      ∀ p, Nat.Prime p → p ∣ q → ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i := by
  let Q := lcmInterval a k * q
  obtain ⟨n,hn,ha,h⟩ := ShiftShadow.choose a b k H (Nat.mul_pos (lcmInterval_pos a k) hq)
  obtain ⟨h₀,h₁,hl,hr⟩ := reads hk hd ha h
  rw [he.neg_one_pow,one_mul] at hl
  rw [← hc] at hr
  have hu := Int.natCast_modEq_iff.mp hl
  refine ⟨n,hn,((dvd_mul_left q (lcmInterval a k)).trans (modulus a b k Q)).trans h,
    h₀,h₁,hu,hr,?_⟩
  intro p hp hpq
  exact (ShiftMirror.rows (by omega : k ≤ d) hp).mpr
    ((exponents hp (lcmInterval_pos _ _) (lcmInterval_pos _ _) hpq hu).trans
      (exponents hp (lcmInterval_pos _ _) (lcmInterval_pos _ _) hpq hr).symm)

end Erdos677.ShiftAnchor
