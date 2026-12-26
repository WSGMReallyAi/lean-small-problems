module

public import LeanSmallProblems.Erdos677.Probe
public import LeanSmallProblems.Erdos677.Reflect
public import LeanSmallProblems.Erdos677.Shadow

/-!
# 共同尺度、正反窗口与周期系数的联合观测

尺度检验使用两个起点在 Z 下的代表元。正反窗口允许任意偏移和其后任意递推步。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Signal Readout Deficit Diagonal Recurrence

variable {m n k C D x y Z : ℕ}

def scale (m n k Z : ℕ) : Probe :=
  ⟨Z, prodI (m % Z) k, -(prodI (n % Z) k : ℤ)⟩

theorem scale_iff :
    (scale m n k Z).ok x y ↔ prodI m k * x ≡ prodI n k * y [MOD Z] := by
  have hx := (Shadow.shifted (Nat.mod_modEq m Z) k).mul_right x
  have hy := (Shadow.shifted (Nat.mod_modEq n Z) k).mul_right y
  have hh : prodI (m%Z) k * x ≡ prodI (n%Z) k * y [MOD Z] ↔
      prodI m k * x ≡ prodI n k * y [MOD Z] :=
    ⟨fun h ↦ hx.symm.trans (h.trans hy),fun h ↦ hx.trans (h.trans hy.symm)⟩
  rw [← hh,Nat.ModEq.comm,Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  simp only [scale,Probe.ok,neg_mul,← sub_eq_add_neg]

theorem scale_eff (m n k Z : ℕ) :
    (scale m n k Z).eff = Z / Z.gcd ((prodI m k).gcd (prodI n k)) := by
  simp only [scale,Probe.eff,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_neg]
  have same {a b : ℕ} (h : a ≡ b [MOD Z]) (c : ℕ) :
      Z.gcd (a.gcd c) = Z.gcd (b.gcd c) := by
    rw [← Nat.gcd_assoc,← Nat.gcd_assoc,Nat.gcd_comm Z a,Nat.gcd_comm Z b,h.gcd_eq]
  rw [same (Shadow.shifted (Nat.mod_modEq m Z) k),Nat.gcd_comm (prodI m k),
    same (Shadow.shifted (Nat.mod_modEq n Z) k),Nat.gcd_comm (prodI n k)]

/-- 恢复指定的有效模数，包含不互素情形。 -/
theorem scaled (m n k q : ℕ) :
    (scale m n k ((prodI m k).gcd (prodI n k) * q)).eff = q := by
  rw [scale_eff,Nat.gcd_eq_right (dvd_mul_right _ _),Nat.mul_div_cancel_left]
  exact Nat.gcd_pos_of_pos_left _ (by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)

inductive Query where
  | commonScale (Z : ℕ)
  | forward (plus : Bool) (t j : ℕ)
  | backward (plus : Bool) (t j : ℕ)
  deriving DecidableEq

def Query.valid (k : ℕ) : Query → Prop
  | .commonScale z => 0 < z
  | .forward _ t j | .backward _ t j => t ≤ k ∧ t ≤ j

def Query.read (m n k : ℕ) : Query → Probe
  | .commonScale z => scale m n k z
  | .forward plus t j =>
    let d := m - n
    let q := if plus then residual (d+t) n (k-t) else residual (d-t) (n+t) (k-t)
    ⟨q,-f (k:ℤ) (-((m:ℤ)-n)) (center m n k) j,f (k:ℤ) ((m:ℤ)-n) (center m n k) j⟩
  | .backward plus t j =>
    let X := m+n+k+1
    let q := if plus then residual (X+t) (n+t) (k-t) else residual (X-t) n (k-t)
    ⟨q,-((-1:ℤ)^k * f (k:ℤ) (-(center m n k)) ((m:ℤ)-n) j),
      f (k:ℤ) (center m n k) ((m:ℤ)-n) j⟩

theorem Query.sound {p : Query} (hm : n + k < m) (hv : p.valid k)
    (hp : prodI m k * C = prodI n k * D) :
    0 < (p.read m n k).q ∧ (p.read m n k).ok C D := by
  have h : m = n + (m-n) := by omega
  cases p with
  | commonScale z => exact ⟨hv,scale_iff.mpr (by rw [hp])⟩
  | forward plus t j =>
    obtain ⟨ht,hj⟩ := hv
    constructor
    · cases plus <;> simp only [read,↓reduceIte,Bool.false_eq_true] <;>
        exact Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega)
    have hd : ((if plus then residual (m-n+t) n (k-t) else
        residual (m-n-t) (n+t) (k-t) : ℕ) : ℤ) ∣ E m n k C D j := by
      split
      · exact Recurrence.plus_dvd h hp ht hj
      · exact Recurrence.minus_dvd h hp ht (by omega) hj
    unfold Probe.ok
    simp only [read]
    convert hd using 1
    unfold E err
    ring
  | backward plus t j =>
    obtain ⟨ht,hj⟩ := hv
    constructor
    · cases plus <;> simp only [read,↓reduceIte,Bool.false_eq_true] <;>
        exact Nat.pos_of_dvd_of_pos (residual_dvd _ _ _) (by omega)
    have hd : ((if plus then residual (m+n+k+1+t) (n+t) (k-t) else
        residual (m+n+k+1-t) n (k-t) : ℕ) : ℤ) ∣ Reflect.F m n k C D j := by
      split
      · exact Reflect.plus_dvd hm hp ht hj
      · exact Reflect.minus_dvd hm hp ht hj
    unfold Probe.ok
    simp only [read]
    convert hd using 1
    unfold Reflect.F err
    ring

end Erdos677.Auxiliary
