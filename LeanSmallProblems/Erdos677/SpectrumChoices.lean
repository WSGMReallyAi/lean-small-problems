module

public import LeanSmallProblems.Erdos677.SpectrumFamily

/-!
# 同一出发区间的两种删端顺序

给定两处相邻素数幂对，从同一个区间只删右端、只删左端均可到达
不可再删的实现。算术间隔条件使两种终点的长度之差可以预先控制。
-/

@[expose] public section
namespace Erdos677.SpectrumChoices
open SpectrumBlock SpectrumFamily
variable {S : Finset ℕ} {c a b L R q r s t : ℕ}

theorem paths (h : Frame S c a b L R)
    (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S)
    (h₁ : q < r) (_h₂ : r ≤ s) (h₃ : s < t)
    (hp : ∀ z ∈ S, z ≤ q ∨ r ≤ z) (hn : ∀ z ∈ S, z ≤ s ∨ t ≤ z) :
    let g := mass a b
    Minimal g (c * r) ((c + 1) * q) ∧ Minimal g (c * t) ((c + 1) * s) ∧
    (∀ v, (c + 1) * q ≤ v → v ≤ (c + 1) * s → mass (c * r) v = g) ∧
    (∀ u, c * r ≤ u → u ≤ c * t → mass u ((c + 1) * s) = g) := by
  have hx := consecutive h hq hr h₁ hp
  have hy := consecutive h hs ht h₃ hn
  have hl := (h.flank r hr).1
  have hu := (h.flank s hs).2.2.2
  exact ⟨hx,hy,
    fun _ h₄ h₅ => Nat.dvd_antisymm (part hl (h₅.trans hu))
      (hx.1.symm.dvd.trans (part le_rfl h₄)),
    fun _ h₄ h₅ => Nat.dvd_antisymm (part (hl.trans h₄) hu)
      (hy.1.symm.dvd.trans (part h₅ le_rfl))⟩

theorem width_gap (h : Frame S c a b L R)
    (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S)
    (h₁ : q < r) (h₂ : r ≤ s) (h₃ : s < t) (hg : 3 * (s - q) ≤ t - s) :
    (c + 1) * s + 1 - c * t + (s - q) ≤ (c + 1) * q + 1 - c * r := by
  have hl := (h.flank r hr).2.1
  have hu := (h.flank q hq).2.2.1
  have hs₀ := (h.flank s hs).2.2.1
  have ht₀ := (h.flank t ht).2.1
  have hc := h.core
  have ha : 3 * s + r ≤ t + 3 * q := by omega
  have hb := Nat.mul_le_mul_left c ha
  have hz := Nat.mul_le_mul_left c h₂
  have hv := Nat.mul_le_mul_left c h₁.le
  have hd := Nat.mul_le_mul_left (s - q) h.scale
  rw [Nat.mul_one,Nat.mul_comm (s - q),Nat.mul_sub] at hd
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm c 3,Nat.mul_left_comm c 3] at hb
  simp only [add_mul,one_mul] at hu hs₀ ⊢
  omega

end Erdos677.SpectrumChoices
