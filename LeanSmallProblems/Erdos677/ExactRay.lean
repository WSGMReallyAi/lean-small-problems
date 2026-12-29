module

public import LeanSmallProblems.Erdos677.HitMinimum

/-!
# 共同部分在一条有理直线上的精确分解

沿 (A,B) = (v r,u r) 取到的 r 是连续的一段。所有超过交叉差上界的
共同素数幂都必须来自这一段。没有假设两段最小公倍数相等。
-/

@[expose] public section
namespace Erdos677.ExactRay
open Finset JetDefect

variable {x y k u v r A B q T : ℕ}

def base (x y u v : ℕ) := max (x / v) (y / u)

def len (x y k u v : ℕ) := min ((x + k) / v) ((y + k) / u) - base x y u v

def part (x y k u v : ℕ) := lcmInterval (base x y u v) (len x y k u v)

lemma segment (hu : 0 < u) (hv : 0 < v) :
    r ∈ Ioc (base x y u v) (base x y u v + len x y k u v) ↔
    v * r ∈ Ioc x (x + k) ∧ u * r ∈ Ioc y (y + k) := by
  simp only [mem_Ioc,len,base]
  rw [show v * r = r * v by ring,show u * r = r * u by ring,
    ← Nat.div_lt_iff_lt_mul hv, ← Nat.div_lt_iff_lt_mul hu,
    ← Nat.le_div_iff_mul_le hv, ← Nat.le_div_iff_mul_le hu]
  omega

theorem bound (x y k v : ℕ) (hu : 0 < u) : len x y k u v ≤ k / u + 1 := by
  have hd : (y + k) / u ≤ y / u + k / u + 1 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hu]
    nlinarith only [Nat.div_add_mod y u, Nat.div_add_mod k u,
      Nat.mod_lt y hu, Nat.mod_lt k hu]
  have := Nat.zero_le (k / u)
  unfold len base
  omega

theorem inside (x y k : ℕ) (hu : 0 < u) (hv : 0 < v) :
    part x y k u v ∣ common y x k := by
  unfold part lcmInterval
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨h₁,h₂⟩ := (segment hu hv).mp hr
  rw [mem_Ioc] at h₁ h₂
  exact Nat.dvd_gcd ((dvd_mul_left _ _).trans (dvd_lcmInterval h₂.1 h₂.2))
    ((dvd_mul_left _ _).trans (dvd_lcmInterval h₁.1 h₁.2))

lemma scale (hv : 0 < v) (hc : u.Coprime v) (ha : A ∈ Ioc x (x + k))
    (hb : B ∈ Ioc y (y + k)) (he : u * A = v * B) (hd : q ∣ A) (hf : q ∣ B) :
    ∃ r, v * r ∈ Ioc x (x + k) ∧ u * r ∈ Ioc y (y + k) ∧ q ∣ r := by
  obtain ⟨r,rfl⟩ := hc.symm.dvd_of_dvd_mul_left (show v ∣ u * A from ⟨B,he⟩)
  rw [mul_left_comm] at he
  obtain rfl := Nat.eq_of_mul_eq_mul_left hv he
  refine ⟨r,ha,hb,?_⟩
  have ht := Nat.dvd_gcd hf hd
  rwa [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at ht

lemma outside (hvu : v ≤ u)
    (hl : u * x ≤ v * y + T) (hr : v * y ≤ u * x + T)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc y (y + k))
    (hd : q ∣ A) (hf : q ∣ B) (hq : T + u * k < q) : u * A = v * B := by
  rw [mem_Ioc] at ha hb
  have h₁ := hd.mul_left u
  have h₂ := hf.mul_left v
  rcases lt_trichotomy (u * A) (v * B) with h | h | h
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₂ h₁)
    have hn : v * B ≤ u * A + (T + u * k) := by
      nlinarith only [hr, Nat.mul_le_mul_left u ha.1.le, Nat.mul_le_mul_left v hb.2,
        Nat.mul_le_mul_right k hvu]
    omega
  · exact h
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₁ h₂)
    have hn : u * A ≤ v * B + (T + u * k) := by
      nlinarith only [hl, Nat.mul_le_mul_left u ha.2, Nat.mul_le_mul_left v hb.1.le]
    omega

theorem decompose (k : ℕ) (hv : 0 < v) (hvu : v ≤ u) (hc : u.Coprime v)
    (hl : u * x ≤ v * y + T) (hr : v * y ≤ u * x + T) :
    common y x k = Nat.lcm (part x y k u v)
      (Nat.gcd (common y x k) (Nat.lcmUpto (T + u * k))) := by
  have hu := hv.trans_le hvu
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (inside x y k hu hv) (Nat.gcd_dvd_left _ _))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  by_cases hq : p ^ e ≤ T + u * k
  · exact (Nat.dvd_gcd hd (Cross.upto (pow_pos hp.pos e) hq)).trans (Nat.dvd_lcm_right _ _)
  obtain ⟨A,ha,hdA⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he)
    (hd.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨B,hb,hdB⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he)
    (hd.trans (Nat.gcd_dvd_left _ _))
  have heq := outside hvu hl hr ha hb hdA hdB (lt_of_not_ge hq)
  obtain ⟨r,ha',hb',hd'⟩ := scale hv hc ha hb heq hdA hdB
  have hh := mem_Ioc.mp ((segment hu hv).mpr ⟨ha',hb'⟩)
  exact (hd'.trans (dvd_lcmInterval hh.1 hh.2)).trans (Nat.dvd_lcm_left _ _)


/-- 一次命中已足够定出误差上界，甚至不必给出两段起点的距离。 -/
theorem hit (hv : 0 < v) (hvu : v ≤ u) (hc : u.Coprime v)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc y (y + k)) (he : u * A = v * B) :
    0 < len x y k u v ∧
    common y x k = Nat.lcm (part x y k u v)
      (Nat.gcd (common y x k) (Nat.lcmUpto (2 * u * k))) := by
  obtain ⟨r,h₁,h₂,_⟩ := scale hv hc ha hb he (one_dvd A) (one_dvd B)
  have := mem_Ioc.mp ((segment (hv.trans_le hvu) hv).mpr ⟨h₁,h₂⟩)
  refine ⟨by omega,?_⟩
  rw [show 2 * u * k = u * k + u * k by ring]
  rw [mem_Ioc] at ha hb
  apply decompose k hv hvu hc
  · nlinarith only [Nat.mul_le_mul_left u ha.1.le, Nat.mul_le_mul_left v hb.2,
      Nat.mul_le_mul_right k hvu, he]
  · nlinarith only [Nat.mul_le_mul_left u ha.2, Nat.mul_le_mul_left v hb.1.le, he]

theorem price (hv : 0 < v) (hvu : v ≤ u) (hc : u.Coprime v)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc y (y + k)) (he : u * A = v * B) :
    lcmInterval y k ∣ defect y x k * (part x y k u v * Nat.lcmUpto (2 * u * k)) := by
  have hd : common y x k ∣ part x y k u v * Nat.lcmUpto (2 * u * k) := by
    exact (hit hv hvu hc ha hb he).2.dvd.trans (Nat.lcm_dvd (dvd_mul_right _ _)
      ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)))
  exact (JetDefect.split y x k).symm.dvd.trans (Nat.mul_dvd_mul_left _ hd)

end Erdos677.ExactRay
