module

public import LeanSmallProblems.Erdos677.MirrorRatio

/-!
# 两个中心、两组半径的共同 Pell 方程

取 y² = 8x²+1，b² = 8a²+1。内外两对端点 y±b 与 4(x±a)
的乘积相差二倍。只要公因数恰好抵消这个比例，就能保持最小公倍数。
-/

@[expose] public section
namespace Erdos677.MirrorShape

structure Point (x y : ℕ) : Prop where
  pos : 0 < x
  eq : y ^ 2 = 1 + 8 * x ^ 2

variable {a b x y N H : ℕ}

theorem approx (h : Point x y) : x < y ∧ y ≤ 3*x ∧ ¬2 ∣ y := by
  have hp := h.pos
  have he := h.eq
  have h₁ : x < y := by nlinarith
  have h₂ : y ≤ 3*x := by nlinarith
  refine ⟨h₁,h₂,?_⟩
  rintro ⟨z,hz⟩
  rw [hz,mul_pow] at he
  omega

theorem higher (ha : Point a b) (hh : 0 < H) (N : ℕ) :
    ∃ x y : ℕ, Point x y ∧ N < x ∧ x ≡ a [MOD H] ∧ y ≡ b [MOD H] := by
  obtain ⟨u,t,hu,ht,hd,hp⟩ := MirrorRatio.pell (show 0 < 8 by decide) (by norm_num)
    (show 0 < H * (N+1) by positivity)
  have ht' := (Nat.le_mul_of_pos_left (N+1) hh).trans (Nat.le_of_dvd ht hd)
  have hv := (dvd_mul_right H (N+1)).trans hd
  let r := 1 + 16*t^2
  let s := 2*u*t
  have hr : r^2 = 1 + 8*s^2 := by
    unfold r s
    rw [mul_pow,mul_pow,hp]
    ring
  have h₁ : r ≡ 1 [MOD H] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_pow hv (by decide)) _)
  have h₂ : s ≡ 0 [MOD H] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hv _)
  have hb := ha.pos.trans (approx ha).1
  have hl : N < a*r+b*s := by
    have hm := Nat.le_mul_of_pos_left t (by positivity : 0 < 2*u)
    have hn := Nat.le_mul_of_pos_left s hb
    unfold s at *
    omega
  refine ⟨a*r+b*s,b*r+8*a*s,⟨by omega,?_⟩,hl,?_,?_⟩
  · have h₃ : (b*r+8*a*s)^2 = b^2*r^2+16*b*r*a*s+64*a^2*s^2 := by ring
    have h₄ : (a*r+b*s)^2 = a^2*r^2+2*a*r*b*s+b^2*s^2 := by ring
    rw [h₃,h₄,ha.eq,hr]
    ring
  · simpa using (h₁.mul_left a).add (h₂.mul_left b)
  · simpa using (h₁.mul_left b).add (h₂.mul_left (8*a))

theorem gcd_two (h : a ≤ x) (hc : x.Coprime a) : (x-a).gcd (x+a) ∣ 2 := by
  have hl := Nat.gcd_dvd_left (x-a) (x+a)
  have hr := Nat.gcd_dvd_right (x-a) (x+a)
  have hh := Nat.dvd_gcd (dvd_add hl hr) (Nat.dvd_sub hr hl)
  rwa [show x-a+(x+a) = 2*x by omega,show x+a-(x-a) = 2*a by omega,
    Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hh

theorem match_pair (ha : Point a b) (hx : Point x y)
    (hab : 7 * a < x) (he : 2 ∣ x) (hc : x.Coprime a) (hd : y.Coprime b) :
    (4*(x-a)).lcm (4*(x+a)) = (y-b).lcm (y+b) := by
  obtain ⟨hl,hu,ho⟩ := approx hx
  obtain ⟨hl',hu',ho'⟩ := approx ha
  have h₁ : (x-a).gcd (x+a) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (gcd_two (by omega) hc) with h|h
    · exact h
    · have hh := Nat.gcd_dvd_right (x-a) (x+a)
      rw [h] at hh
      exact (Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he (by omega) :
        2 ∣ 1)).elim
  have h₂ : (y-b).gcd (y+b) = 2 :=
    Nat.dvd_antisymm (gcd_two (by omega) hd) (Nat.dvd_gcd (by omega) (by omega))
  have h₃ := Nat.gcd_mul_lcm (4*(x-a)) (4*(x+a))
  have h₄ := Nat.gcd_mul_lcm (y-b) (y+b)
  rw [Nat.gcd_mul_left,h₁,mul_one] at h₃
  rw [h₂] at h₄
  have ht : 4*(x-a)*(4*(x+a)) = 2*((y-b)*(y+b)) := by
    have hv : x-a+a = x := by omega
    have hw : y-b+b = y := by omega
    have h₅ : (x-a)*(x+a) + a^2 = x^2 := by nlinarith [congrArg (· * (x+a)) hv]
    have h₆ : (y-b)*(y+b) + b^2 = y^2 := by nlinarith [congrArg (· * (y+b)) hw]
    nlinarith [hx.eq,ha.eq]
  omega

end Erdos677.MirrorShape
