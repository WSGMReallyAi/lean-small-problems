module

public import LeanSmallProblems.Erdos677.SquareWeight

/-!
# 损耗指数的变化必有一个同向的单位差

单独一个素数不可能把所有删项得到的权重比都判为非平方。
证明逐步比较两段损耗，所取的见证位置允许随素数改变。
-/

@[expose] public section
namespace Erdos677.SquareCoordinate
open Finset Period

variable {p e a b x y k : ℕ}

theorem back (hp : p.Prime) (hx : p ^ (e + 1) < x) (hy : p ^ (e + 1) < y)
    (ha : x.factorization p = e) (hb : e + 1 < y.factorization p) :
    (x - p ^ (e + 1)).factorization p = e ∧
      (y - p ^ (e + 1)).factorization p = e + 1 := by
  have hd : p ^ (e + 1) ∣ y := (hp.pow_dvd_iff_le_factorization
    (show y ≠ 0 by omega)).mpr hb.le
  constructor
  · apply Nat.le_antisymm
    · by_contra! h
      have h₃ := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hx).ne').mpr h
      have h₄ := dvd_add h₃ (dvd_refl (p ^ (e + 1)))
      rw [Nat.sub_add_cancel hx.le,hp.pow_dvd_iff_le_factorization (by omega)] at h₄
      omega
    · rw [← hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hx).ne']
      exact Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization (by omega : x ≠ 0)).mpr ha.ge)
        (pow_dvd_pow p (Nat.le_succ e))
  · apply Nat.le_antisymm
    · by_contra! h
      have h₃ := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hy).ne').mpr h
      have h₄ := Nat.dvd_sub
        ((hp.pow_dvd_iff_le_factorization (by omega : y ≠ 0)).mpr hb) h₃
      rw [Nat.sub_sub_self hy.le,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h₄
      omega
    · rw [← hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hy).ne']
      exact Nat.dvd_sub hd (dvd_refl _)

theorem witness (hp : p.Prime) (h : (loss a k).factorization p < (loss b k).factorization p) :
    ∃ i ∈ Ioc 0 k, (b + i).factorization p = (a + i).factorization p + 1 := by
  induction k with
  | zero => simp [loss] at h
  | succ k ih =>
    by_cases he : (loss a k).factorization p < (loss b k).factorization p
    · obtain ⟨i,hi,hi'⟩ := ih he
      exact ⟨i,Ioc_subset_Ioc le_rfl (Nat.le_succ _) hi,hi'⟩
    have hg (c : ℕ) : ((c + k + 1).gcd (Nat.lcmUpto k)).factorization p =
        min ((c + k + 1).factorization p) (Nat.log p k) := by
      rw [Nat.factorization_gcd (by omega) (Nat.lcmUpto_pos _).ne',Finsupp.inf_apply,
        Nat.factorization_lcmUpto _ hp]
    have hn (c : ℕ) := (Nat.gcd_pos_of_pos_left (Nat.lcmUpto k)
      (by omega : 0 < c + k + 1)).ne'
    rw [loss,loss,Nat.factorization_mul (hn a) (loss_pos _ _).ne',
      Nat.factorization_mul (hn b) (loss_pos _ _).ne',Finsupp.add_apply,
      Finsupp.add_apply,hg,hg] at h
    let e := (a + k + 1).factorization p
    have he₁ : e < Nat.log p k := by unfold e; omega
    have he₂ : e < (b + k + 1).factorization p := by unfold e; omega
    by_cases h₀ : (b + k + 1).factorization p = e + 1
    · exact ⟨k + 1,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by simpa [e,add_assoc] using h₀⟩
    have hk : k ≠ 0 := by intro eq; simp [eq] at he₁
    have hq : p ^ (e + 1) ≤ k := (Nat.le_log_iff_pow_le hp.one_lt hk).mp he₁
    have ⟨h₁,h₂⟩ := back hp (by omega : p ^ (e + 1) < a + k + 1)
      (by omega : p ^ (e + 1) < b + k + 1) rfl (by omega)
    refine ⟨k + 1 - p ^ (e + 1),mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [← Nat.add_sub_assoc (by omega : p ^ (e + 1) ≤ k + 1),← add_assoc,
      ← Nat.add_sub_assoc (by omega : p ^ (e + 1) ≤ k + 1),← add_assoc,h₁,h₂]

theorem loss_eq (hp : p.Prime) (h : ∀ i ∈ Ioc 0 k,
    (a + i).factorization p % 2 = (b + i).factorization p % 2) :
    (loss a k).factorization p = (loss b k).factorization p := by
  rcases lt_trichotomy ((loss a k).factorization p) ((loss b k).factorization p) with hl|he|hl
  · obtain ⟨i,hi,hu⟩ := witness hp hl
    have := h i hi
    omega
  · exact he
  · obtain ⟨i,hi,hu⟩ := witness hp hl
    have := h i hi
    omega

end Erdos677.SquareCoordinate
