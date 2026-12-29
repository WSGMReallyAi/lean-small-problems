module

public import LeanSmallProblems.Erdos677.BandCore
public import LeanSmallProblems.Erdos677.Period

/-!
# 两个端点和一个中间缺口给出的三项冲突
-/

@[expose] public section
namespace Erdos677.BandTriple
open Finset EscapeClock Period

variable {k n y x p q B h : ℕ}

theorem pairs (hk : 2 ≤ k) (hn : 0 < n) (hp : p ∣ n + 1) (hq : q ∣ n + k)
    (hh : 0 < h) (hu : h < k) (hr : k + h ∣ n) :
    (p ∣ lcmInterval (n - 1) k ∧ k + h ∣ lcmInterval (n - 1) k) ∧
    (p ∣ lcmInterval n k ∧ q ∣ lcmInterval n k) ∧
    (k + h ∣ lcmInterval (n + h) k ∧ q ∣ lcmInterval (n + h) k) := by
  exact ⟨⟨hp.trans (dvd_lcmInterval (by omega) (by omega)),
    hr.trans (dvd_lcmInterval (by omega) (by omega))⟩,
    ⟨hp.trans (dvd_lcmInterval (by omega) (by omega)),hq.trans (dvd_lcmInterval
      (by omega) (by omega))⟩,
    ⟨(dvd_add hr (dvd_refl (k + h))).trans (dvd_lcmInterval (by omega) (by omega)),
      hq.trans (dvd_lcmInterval (by omega) (by omega))⟩⟩

lemma lock {i : ℕ} (hl : 1 ≤ i) (hi : i ≤ k) (hb : y ≤ n + B) (ha : n ≤ y + B)
    (hp : IsPrimePow p) (hu : k + B ≤ p) (hd : p ∣ n + i)
    (he : p ∣ lcmInterval y k) : y < n + i ∧ n + i ≤ y + k := by
  have ht := (arrival hp).mpr he
  have hh := first_hit y hp.pos
  have hl' := first_pos y hp.pos
  rcases lt_trichotomy (y + first y p) (n + i) with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < n + i - (y + first y p)) (Nat.dvd_sub hd hh)
    omega
  · omega
  have := Nat.le_of_dvd (by omega : 0 < y + first y p - (n + i)) (Nat.dvd_sub hh hd)
  omega

theorem reject (hk : 0 < k) (hp : IsPrimePow p) (hq : IsPrimePow q)
    (hh : 0 < h) (hr : IsPrimePow (k + h)) (hu : k + B ≤ p) (hv : k + B ≤ q)
    (hl : p ∣ n + 1) (hd : q ∣ n + k) (hm : k + h ∣ n)
    (ha : n ≤ y + B) (hb : y ≤ n + B)
    (h₁ : p ∣ lcmInterval y k) (h₂ : q ∣ lcmInterval y k) (h₃ : k + h ∣ lcmInterval y k) :
    False := by
  have h₄ := lock le_rfl hk hb ha hp hu hl h₁
  have h' := lock hk le_rfl hb ha hq hv hd h₂
  have hy : y = n := by omega
  subst y
  have ht := (arrival hr).mpr h₃
  rw [first,Nat.dvd_iff_mod_eq_zero.mp hm] at ht
  omega

theorem deny (hk : 0 < k) (hp : IsPrimePow p) (hq : IsPrimePow q)
    (hh : 0 < h) (hr : IsPrimePow (k + h)) (hu : 2 * k ≤ p) (hv : 2 * k ≤ q)
    (hx₁ : p ∣ lcmInterval x k) (hx₂ : q ∣ lcmInterval x k)
    (hx₃ : k + h ∣ lcmInterval x k)
    (pack : ∀ u v : ℕ, 0 < v → v < u → v * u ∣ Nat.lcmUpto k →
      ∃ n : ℕ, p ∣ n + 1 ∧ q ∣ n + k ∧ k + h ∣ n ∧
        (n + 1) ^ k * v ≤ prodI x k * u ∧ prodI x k * u ≤ (n + k) ^ k * v)
    (hy : x + k ≤ y) : lcmInterval x k ≠ lcmInterval y k := by
  intro he
  have h₁ := squeeze (by omega : y = x + (y - x)) rfl (by omega) hk
  have h₂ : coef x y k * coef y x k ∣ Nat.lcmUpto k :=
    h₁.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have h₃ := coef_pos x y k
  obtain ⟨n,hl,hd,hm,hs,ht⟩ := pack _ _ h₃ (Period.strict hk hy he.symm) h₂
  rw [← (exact_ratio y x k).mp he.symm] at hs ht
  have h₄ := (Nat.pow_le_pow_iff_left hk.ne').mp
    ((Nat.le_of_mul_le_mul_right hs h₃).trans (prodI_le_pow y k))
  have h₅ := (Nat.pow_le_pow_iff_left hk.ne').mp
    ((pow_le_prodI y k).trans (Nat.le_of_mul_le_mul_right ht h₃))
  rw [he] at hx₁ hx₂ hx₃
  exact reject (B := k) hk hp hq hh hr (by omega) (by omega) hl hd hm
    (by omega) (by omega) hx₁ hx₂ hx₃

end Erdos677.BandTriple
