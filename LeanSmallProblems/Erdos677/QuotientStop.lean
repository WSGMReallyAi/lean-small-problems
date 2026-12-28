module

public import LeanSmallProblems.Erdos677.QuotientCover
public import LeanSmallProblems.Erdos677.Strip

/-!
# 两素数幂以外的余因子可变时的统一终止范围

把显式的间距上界接到实际高度和失败行。没有进行候选枚举。
-/

@[expose] public section
namespace Erdos677.QuotientStop
open Finset QuotientRead

variable {p q k n d r e f : ℕ}

def constant (k : ℕ) := k * 2^k * Nat.lcmUpto k ^ (4*k+2)

theorem simplify (hk : 0 < k) (r : ℕ) :
    QuotientTwo.limit k (r ^ 2 * Nat.lcmUpto k ^ 2) = constant k * r ^ (2 * k) := by
  cases k with
  | zero => omega
  | succ k =>
    unfold QuotientTwo.limit constant
    dsimp
    ring

theorem joint (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hp : p.Prime) (hq : q.Prime) (hr : d = r * (p ^ e * q ^ f)) :
    d ≤ constant k * r ^ (2 * k) ∧ n + d + n + k + 1 ≤ 2 * Nat.lcmUpto k * k * d := by
  have h := QuotientCover.powers hk hd hc hp hq hr
  rw [simplify (by omega)] at h
  exact ⟨h,Recurrence.height_gap rfl (by omega) hd le_rfl hc.dvd⟩

theorem variable_part (hk : 2 ≤ k) (hd : k ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hp : p.Prime) (hq : q.Prime) (hr : d = r * (p ^ e * q ^ f))
    (hs : r ^ (4 * k) ≤ d) :
    d ≤ constant k ^ 2 ∧ n + d + n + k + 1 ≤ 2 * Nat.lcmUpto k * k * constant k ^ 2 := by
  obtain ⟨h₁,h₂⟩ := joint hk hd hc hp hq hr
  have ht := Nat.pow_le_pow_left h₁ 2
  rw [mul_pow,← pow_mul,show 2*k*2 = 4*k by ring,sq d] at ht
  have hu := Nat.le_of_mul_le_mul_right (ht.trans (Nat.mul_le_mul_left _ hs))
    (by omega : 0 < d)
  exact ⟨hu,h₂.trans (Nat.mul_le_mul_left _ hu)⟩

theorem failure (hk : 2 ≤ k) (hd : k ≤ d)
    (hp : p.Prime) (hq : q.Prime) (hr : d = r * (p ^ e * q ^ f))
    (hs : r ^ (4 * k) ≤ d)
    (h : constant k ^ 2 < d ∨ 2 * Nat.lcmUpto k * k * constant k ^ 2 < n + d + n + k + 1) :
    ∃ i ∈ Ioc 0 k, ¬ row (n+d) n k 3 (n+d+i) := by
  apply (QuotientDecision.witness (by omega) (by omega)).mp
  intro hc
  obtain ⟨h₁,h₂⟩ := variable_part hk hd hc hp hq hr hs
  exact h.elim h₁.not_gt h₂.not_gt

end Erdos677.QuotientStop
