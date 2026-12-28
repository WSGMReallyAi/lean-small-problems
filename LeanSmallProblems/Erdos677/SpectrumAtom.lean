module

public import LeanSmallProblems.Erdos677.SpectrumBlock

/-!
# 最小公倍数的局部乘法恒等式

相邻两个子段的公因数中，内部区间未提供的部分至多一个素数。
恰在两端是同一素数幂的相邻倍数时出现这个因子。
-/

@[expose] public section
namespace Erdos677.SpectrumAtom
open SpectrumBlock

variable {a b p q e : ℕ}

def both (a b : ℕ) := Nat.gcd (mass a (b - 1)) (mass (a + 1) b)
def middle (a b : ℕ) := mass (a + 1) (b - 1)
def atom (a b : ℕ) := both a b / middle a b

theorem divides (a b : ℕ) : middle a b ∣ both a b :=
  Nat.dvd_gcd (part (by omega) le_rfl) (part le_rfl (by omega))

theorem factor (a b : ℕ) : middle a b * atom a b = both a b :=
  Nat.mul_div_cancel' (divides a b)

theorem adjacent (ha : 0 < a) (hab : a < b) (hq : IsPrimePow q) :
    q ∣ both a b ∧ ¬q ∣ middle a b ↔ q = b - a ∧ q ∣ a := by
  constructor
  · rintro ⟨hd,hn⟩
    obtain ⟨hl,hr⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨s,hs,hs',h₁⟩ := (hit ha hq).mp hl
    obtain ⟨t,ht,ht',h₂⟩ := (hit (by omega : 0 < a + 1) hq).mp hr
    have hs₀ : s = a := by
      by_contra! h
      exact hn (h₁.trans (entry (by omega) hs'))
    have ht₀ : t = b := by
      by_contra! h
      exact hn (h₂.trans (entry ht (by omega)))
    subst s t
    have hu := Nat.le_of_dvd (show 0 < b - a by omega) (Nat.dvd_sub h₂ h₁)
    have hpos := hq.pos
    refine ⟨?_,h₁⟩
    by_contra! h
    exact hn ((dvd_add h₁ dvd_rfl).trans
      (entry (by omega : a + 1 ≤ a + q) (by omega : a + q ≤ b - 1)))
  · rintro ⟨he,hd⟩
    have hb : q ∣ b := by
      simpa only [show a + q = b by omega] using (dvd_add hd (dvd_refl q))
    refine ⟨Nat.dvd_gcd (hd.trans (entry le_rfl (by omega)))
      (hb.trans (entry (by omega) le_rfl)),?_⟩
    intro hh
    obtain ⟨z,hz,hz',hz₀⟩ := (hit (by omega : 0 < a + 1) hq).mp hh
    have := Nat.le_of_dvd (show 0 < z - a by omega) (Nat.dvd_sub hz₀ hd)
    omega

theorem unit_iff (ha : 0 < a) (hab : a < b) :
    atom a b = 1 ↔ ¬(IsPrimePow (b - a) ∧ b - a ∣ a) := by
  have h := factor a b
  constructor
  · rintro he ⟨hq,hd⟩
    obtain ⟨hd',hn⟩ := (adjacent ha hab hq).mpr ⟨rfl,hd⟩
    rw [he,mul_one] at h
    exact hn (hd'.trans h.symm.dvd)
  · intro hn
    have he : both a b ∣ middle a b := by
      by_contra hh
      obtain ⟨q,hq,hd,hm⟩ := witness hh
      obtain ⟨rfl,h₀⟩ := (adjacent ha hab hq).mp ⟨hd,hm⟩
      exact hn ⟨hq,h₀⟩
    rw [atom,Nat.dvd_antisymm he (divides a b)]
    exact Nat.div_self (positive (by omega : 0 < a + 1) _)

theorem prime_value (ha : 0 < a) (hp : p.Prime) (he : 0 < e)
    (hgap : b - a = p ^ e) (hd : p ^ e ∣ a) : atom a b = p := by
  have hq : IsPrimePow (b - a) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,hgap.symm⟩
  have hab : a < b := by have := hq.pos; omega
  have hn := (unit_iff ha hab).not.mpr (not_not.mpr ⟨hq,hgap ▸ hd⟩)
  have hdiv : both a b ∣ middle a b * p := by
    by_contra hh
    obtain ⟨q,hp',hd',hm⟩ := witness hh
    obtain ⟨he',_⟩ := (adjacent ha hab hp').mp
      ⟨hd',fun h => hm (h.trans (dvd_mul_right _ _))⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hs : p ^ r < b - a := by rw [hgap]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hpos := pow_pos hp.pos r
    have hw : p ^ r ∣ a := (Nat.pow_dvd_pow p (by omega : r ≤ r + 1)).trans hd
    have hu : p ^ r ∣ middle a b :=
      (dvd_add hw dvd_rfl).trans (entry (by omega : a + 1 ≤ a + p ^ r) (by omega))
    exact hm (by rw [he',hgap,pow_succ]; exact Nat.mul_dvd_mul_right hu p)
  have hpos : 0 < middle a b := positive (by omega : 0 < a + 1) _
  rw [← factor a b,Nat.mul_dvd_mul_iff_left hpos] at hdiv
  exact ((Nat.dvd_prime hp).mp hdiv).resolve_left hn

theorem rectangle (hab : a < b) :
    mass a (b - 1) * mass (a + 1) b = mass a b * middle a b * atom a b := by
  rw [mul_assoc,factor,← combine hab,mul_comm _ (both a b)]
  exact (Nat.gcd_mul_lcm _ _).symm

end Erdos677.SpectrumAtom
