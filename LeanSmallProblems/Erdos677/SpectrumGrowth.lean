module

public import LeanSmallProblems.Erdos677.SpectrumCorner
public import LeanSmallProblems.Erdos677.Signal
public import LeanSmallProblems.Erdos677.Gcd

/-!
# 把区间延长一项的精确规则

相邻剥离的可逆性只由端点和剩余长度决定。
-/

@[expose] public section
namespace Erdos677.SpectrumGrowth
open SpectrumBlock SpectrumAtom SpectrumCorner

variable {a b g : ℕ}

theorem base (ha : 0 < a) (hab : a ≤ b) : Nat.lcmUpto (b + 1 - a) ∣ mass a b := by
  rw [portion ha hab]
  exact Signal.base_dvd _ _

theorem shift_left (ha : 0 < a) (hab : a < b) :
    a ∣ mass (a + 1) b ↔ a ∣ Nat.lcmUpto (b - a) := by
  constructor
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hqa,hqn⟩ := witness hn
    obtain ⟨z,hl,hr,hz⟩ := (hit (by omega : 0 < a + 1) hq).mp (hqa.trans hd)
    have := Nat.le_of_dvd (by omega : 0 < z - a) (Nat.dvd_sub hz hqa)
    exact hqn (Cross.upto hq.pos (by omega))
  · intro hd
    have hb := base (by omega : 0 < a + 1) hab
    rw [show b + 1 - (a + 1) = b - a by omega] at hb
    exact hd.trans hb

theorem shift_right (ha : 0 < a) (hab : a < b) :
    b ∣ mass a (b - 1) ↔ b ∣ Nat.lcmUpto (b - a) := by
  constructor
  · intro hd
    by_contra hn
    obtain ⟨q,hq,hqb,hqn⟩ := witness hn
    obtain ⟨z,hl,hr,hz⟩ := (hit ha hq).mp (hqb.trans hd)
    have := Nat.le_of_dvd (by omega : 0 < b - z) (Nat.dvd_sub hqb hz)
    exact hqn (Cross.upto hq.pos (by omega))
  · intro hd
    have hb := base ha (by omega : a ≤ b - 1)
    rw [show b - 1 + 1 - a = b - a by omega] at hb
    exact hd.trans hb

theorem peel_left (ha : 0 < a) (hab : a < b) :
    mass (a + 1) b = mass a b ↔ a ∣ Nat.lcmUpto (b - a) := by
  rw [← shift_left ha hab]
  refine ⟨fun h => h.symm ▸ entry le_rfl hab.le,fun h =>
    Nat.dvd_antisymm (part (by omega) le_rfl) (all_dvd.mpr ?_)⟩
  intro t hl hr
  rcases hl.eq_or_lt with ht|ht
  · exact ht ▸ h
  · exact entry ht hr

theorem peel_right (ha : 0 < a) (hab : a < b) :
    mass a (b - 1) = mass a b ↔ b ∣ Nat.lcmUpto (b - a) := by
  rw [← shift_right ha hab]
  refine ⟨fun h => h.symm ▸ entry hab.le le_rfl,fun h =>
    Nat.dvd_antisymm (part le_rfl (by omega)) (all_dvd.mpr ?_)⟩
  intro t hl hr
  rcases hr.eq_or_lt with ht|ht
  · exact ht.symm ▸ h
  · exact entry hl (by omega)

theorem arithmetic (ha : 0 < a) (hab : a < b) :
    Corner g a b ↔ mass a b = g ∧ IsPrimePow (b - a) ∧ b - a ∣ a ∧
      a ∣ Nat.lcmUpto (b - a) ∧ b ∣ Nat.lcmUpto (b - a) := by
  constructor
  · intro h
    exact ⟨whole h,(label h).1,(label h).2,
      (peel_left ha hab).mp (h.right.trans (whole h).symm),
      (peel_right ha hab).mp (h.left.trans (whole h).symm)⟩
  · rintro ⟨hg,hq,hd,hl,hr⟩
    exact (classify ha hab (((peel_right ha hab).mpr hr).trans hg)
      (((peel_left ha hab).mpr hl).trans hg)).mpr ⟨hq,hd⟩

end Erdos677.SpectrumGrowth
