module

public import LeanSmallProblems.Erdos677.PacketScales

/-!
# 分母有界的局部坐标与首个非零系数的整除

分母引起的损失只取一次，与局部消失阶数无关。
见 notes/erdos677-first-coefficient.md。
-/

@[expose] public section
namespace Erdos677.Jets
open MvPolynomial

/-- 有理数 x 可以用与 d 互素的分母写成模 d 的整数 a。 -/
def Residue (d : ℕ) (x : ℚ) (a : ℤ) : Prop :=
  ∃ u : ℕ, d.Coprime u ∧ ∃ v : ℤ, (x - a) * u = (d : ℚ) * v

variable {d : ℕ} {x y : ℚ} {a b : ℤ}

theorem constant (d : ℕ) (a : ℤ) : Residue d a a := by
  exact ⟨1, Nat.coprime_one_right _, 0, by simp⟩

theorem add (ha : Residue d x a) (hb : Residue d y b) :
    Residue d (x + y) (a + b) := by
  obtain ⟨u,hu,v,hv⟩ := ha
  obtain ⟨w,hw,z,hz⟩ := hb
  refine ⟨u * w, hu.mul_right hw, v * w + z * u, ?_⟩
  push_cast
  linear_combination (w : ℚ) * hv + (u : ℚ) * hz

theorem mul (ha : Residue d x a) (hb : Residue d y b) :
    Residue d (x * y) (a * b) := by
  obtain ⟨u,hu,v,hv⟩ := ha
  obtain ⟨w,hw,z,hz⟩ := hb
  refine ⟨u * w, hu.mul_right hw, v * w * b + z * u * a + d * v * z, ?_⟩
  push_cast
  linear_combination (w : ℚ) * y * hv + ((u : ℚ) * a + (d : ℚ) * v) * hz

theorem vanish (ha : Residue d 0 a) : d ∣ a.natAbs := by
  obtain ⟨u,hu,v,hv⟩ := ha
  have he : a * (u : ℤ) = (d : ℤ) * (-v) := by
    have h : (a : ℚ) * u = (d : ℚ) * (-(v : ℚ)) := by linear_combination -hv
    exact_mod_cast h
  apply hu.dvd_of_dvd_mul_right
  have hd : (d : ℤ) ∣ a * u := ⟨-v,he⟩
  simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd

theorem evaluate {ι : Type*} (f : ι → ℚ) (h : ∀ i, Residue d (f i) 0)
    (P : MvPolynomial ι ℤ) : Residue d (aeval f P) (eval 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using constant d a
  | add _ _ hp hq => simpa only [map_add] using add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, eval_X]
    exact mul hp (h i)

/-- g 整除原坐标，D 是统一分母上界（整除意义）。 -/
theorem at_scaled {g D : ℕ} (hD : 0 < D) (hx : ∃ v : ℤ, x * D = (g : ℚ) * v) :
    Residue (g / g.gcd D) x 0 := by
  obtain ⟨v,hv⟩ := hx
  have hp := Nat.gcd_pos_of_pos_right g hD
  refine ⟨D / g.gcd D, Nat.coprime_div_gcd_div_gcd hp, v, ?_⟩
  have h₁ : ((D / g.gcd D : ℕ) : ℚ) * g.gcd D = D := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right g D)
  have h₂ : ((g / g.gcd D : ℕ) : ℚ) * g.gcd D = g := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left g D)
  apply mul_right_cancel₀ (show (g.gcd D : ℚ) ≠ 0 by positivity)
  push_cast
  linear_combination hv + x * h₁ - (v : ℚ) * h₂

/-- 只用有限阶分解。两个式子含有同一个误差 z，消去后可在有理数中除去 x 的幂。 -/
theorem leading {r : ℕ} {z u v j h : ℚ} (hx : x ≠ 0)
    (hx0 : Residue d x 0) (hu : Residue d u 1) (hv : Residue d v a)
    (hj : Residue d j b) {c : ℤ} (hh : Residue d h c)
    (hf : z * u + x ^ (r + 1) * j = 0) (hg : z * h + x ^ r * v = 0) :
    d ∣ a.natAbs := by
  have he : u * v + x * j * (-h) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero r hx)
    rw [pow_succ] at hf
    linear_combination u * hg - h * hf
  have hh' : Residue d (-h) (-c) := by
    simpa using mul (constant d (-1)) hh
  have h₁ := add (mul hu hv) (mul (mul hx0 hj) hh')
  rw [he, one_mul, zero_mul, zero_mul, add_zero] at h₁
  exact vanish h₁

/-- 沿光滑分支截到首个非零系数时，若局部参数为零，则偏离分支的坐标
非零。此时模数本身为一。 -/
theorem leading_or_trivial {r : ℕ} {z u v j h : ℚ} (hn : x ≠ 0 ∨ z ≠ 0)
    (hx0 : Residue d x 0) (hu : Residue d u 1) (hv : Residue d v a)
    (hj : Residue d j b) {c : ℤ} (hh : Residue d h c)
    (hf : z * u + x ^ (r + 1) * j = 0) (hg : z * h + x ^ r * v = 0) :
    d ∣ a.natAbs := by
  by_cases hx : x = 0
  · have hz := hn.resolve_left (not_not.mpr hx)
    have he : u = 0 := by simpa [hx, hz] using hf
    rw [he] at hu
    exact dvd_trans (show d ∣ 1 by simpa using vanish hu) (one_dvd _)
  · exact leading hx hx0 hu hv hj hh hf hg

/-- 将格上截断恒等式代入同一个实际点。允许任意数量的整坐标。 -/
theorem local_dvd {ι : Type*} {g D : ℕ} (hD : 0 < D) (p : ι → ℚ)
    (hp : ∀ i, ∃ n : ℤ, p i * D = (g : ℚ) * n)
    (T Z U V J R : MvPolynomial ι ℤ) (r : ℕ)
    (ht : eval 0 T = 0) (hu : eval 0 U = 1)
    (hn : aeval p T ≠ 0 ∨ aeval p Z ≠ 0)
    (hf : aeval p (Z * U + T ^ (r + 1) * J) = 0)
    (hg : aeval p (Z * R + T ^ r * V) = 0) :
    g / g.gcd D ∣ (eval 0 V).natAbs := by
  have he := evaluate p (fun i ↦ at_scaled hD (hp i))
  have h₁ := he T
  have h₂ := he U
  rw [ht] at h₁
  rw [hu] at h₂
  simp only [map_add, map_mul, map_pow] at hf hg
  exact leading_or_trivial hn h₁ h₂ (he V) (he J) (he R) hf hg

open Packets in
theorem packet_dvd_coeff {ι : Type*} (m n k : ℕ) (z : ℕ × ℕ) (p : ι → ℚ)
    (hp : ∀ i, ∃ a : ℤ, p i * (Nat.lcmUpto k) = (cell m n z : ℚ) * a)
    (T Z U V J R : MvPolynomial ι ℤ) (r : ℕ)
    (ht : eval 0 T = 0) (hu : eval 0 U = 1)
    (hn : aeval p T ≠ 0 ∨ aeval p Z ≠ 0)
    (hf : aeval p (Z * U + T ^ (r + 1) * J) = 0)
    (hg : aeval p (Z * R + T ^ r * V) = 0) :
    packet m n k z ∣ (eval 0 V).natAbs :=
  local_dvd (Nat.lcmUpto_pos k) p hp T Z U V J R r ht hu hn hf hg

end Erdos677.Jets
