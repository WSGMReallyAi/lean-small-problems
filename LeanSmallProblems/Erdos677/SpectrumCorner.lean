module

public import LeanSmallProblems.Erdos677.SpectrumAtom

/-!
# 两个方向分别可删而不能同时删的全部情形

给定闭区间的两个相邻子区间都取值 g。若内部区间的最小公倍数
发生变化，下降因子恰是一个素数，且对应的幂就是两端距离。
-/

@[expose] public section
namespace Erdos677.SpectrumCorner
open SpectrumBlock SpectrumAtom

variable {a b g q p e : ℕ}

structure Corner (g a b : ℕ) : Prop where
  pos : 0 < a
  lt : a < b
  left : mass a (b - 1) = g
  right : mass (a + 1) b = g
  loss : middle a b ≠ g

theorem whole (h : Corner g a b) : mass a b = g := by
  rw [← combine h.lt,h.left,h.right,Nat.lcm_self]

theorem joint (h : Corner g a b) : both a b = g := by
  rw [both,h.left,h.right,Nat.gcd_self]

theorem classify (ha : 0 < a) (hab : a < b) (hl : mass a (b - 1) = g)
    (hr : mass (a + 1) b = g) :
    Corner g a b ↔ IsPrimePow (b - a) ∧ b - a ∣ a := by
  constructor
  · intro h
    by_contra hn
    have hf := factor a b
    rw [(unit_iff ha hab).mpr hn,mul_one,joint h] at hf
    exact h.loss hf
  · rintro ⟨hq,hd⟩
    obtain ⟨hb,hn⟩ := (adjacent ha hab hq).mpr ⟨rfl,hd⟩
    rw [both,hl,hr,Nat.gcd_self] at hb
    exact ⟨ha,hab,hl,hr,fun hh => hn (hh.symm ▸ hb)⟩

theorem label (h : Corner g a b) : IsPrimePow (b - a) ∧ b - a ∣ a :=
  (classify h.pos h.lt h.left h.right).mp h

theorem descent (h : Corner g a b) (hp : p.Prime) (he : 0 < e)
    (hq : b - a = p ^ e) : g = middle a b * p := by
  have hf := factor a b
  rw [prime_value h.pos hp he hq (hq ▸ (label h).2),joint h] at hf
  exact hf.symm

theorem missing (h : Corner g a b) (hq : IsPrimePow q) :
    q ∣ g ∧ ¬q ∣ middle a b ↔ q = b - a := by
  rw [← joint h,adjacent h.pos h.lt hq]
  exact ⟨And.left,fun ht => ⟨ht,ht.symm ▸ (label h).2⟩⟩

theorem maximal_power (h : Corner g a b) (hp : p.Prime) (he : 0 < e)
    (hq : b - a = p ^ e) : g.factorization p = e := by
  have hpos := positive h.pos b
  rw [whole h] at hpos
  have hd : p ^ e ∣ g ∧ ¬p ^ e ∣ middle a b :=
    (missing h ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩)).mpr hq.symm
  have h₁ := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hd.1
  have h₂ : ¬p ^ (e+1) ∣ g := by
    intro hh
    rw [pow_succ,descent h hp he hq,Nat.mul_dvd_mul_iff_right hp.pos] at hh
    exact hd.2 hh
  rw [hp.pow_dvd_iff_le_factorization hpos.ne'] at h₂
  omega

theorem pullback (h : Corner g a b) :
    ∃ p e, p.Prime ∧ 0 < e ∧ b - a = p ^ e ∧ g.factorization p = e ∧
      middle a b * p = g ∧ middle a b < g := by
  obtain ⟨p,e,hp,he,hq⟩ := (isPrimePow_nat_iff _).mp (label h).1
  have hd := descent h hp he hq.symm
  have h₀ : 0 < middle a b := positive (Nat.zero_lt_succ _) _
  exact ⟨p,e,hp,he,hq.symm,maximal_power h hp he hq.symm,hd.symm,
    (lt_mul_of_one_lt_right h₀ hp.one_lt).trans_eq hd.symm⟩

end Erdos677.SpectrumCorner
