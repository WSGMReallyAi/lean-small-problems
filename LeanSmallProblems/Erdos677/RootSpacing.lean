module

public import LeanSmallProblems.Erdos677.RootMatrix
public import LeanSmallProblems.Erdos677.OverlapRigidity

/-!
# 共同周期与两根的中心公因数相乘

即使公因数与周期不互素，两个中心向量的行列式仍被公共周期的两倍
乘以两个中心公因数的最小公倍数整除。由此得到不依赖高度带是否相交的间隔。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {k m n m' n' g X Y X' Y' : ℕ}

theorem cross_one (hx : X ≡ X' [MOD g]) (hy : Y ≡ Y' [MOD g]) :
    X * Y' ≡ X' * Y [MOD g * X.gcd Y] := by
  have ha := hy.symm.mul_left' X
  rw [mul_comm X g] at ha
  exact (ha.of_dvd (mul_dvd_mul_left g (Nat.gcd_dvd_left _ _))).trans
    ((hx.mul_right' Y).of_dvd (mul_dvd_mul_left g (Nat.gcd_dvd_right _ _)))

theorem cross_both (hx : X ≡ X' [MOD 2 * g]) (hy : Y ≡ Y' [MOD 2 * g]) :
    X * Y' ≡ X' * Y [MOD 2 * (g * (X.gcd Y).lcm (X'.gcd Y'))] := by
  rw [← mul_assoc, ← Nat.lcm_mul_left]
  exact Nat.mod_lcm (cross_one hx hy) (cross_one hx.symm hy.symm).symm

def spacing (m n m' n' k g : ℕ) :=
  g * ((center m k).gcd (center n k)).lcm ((center m' k).gcd (center n' k))

/-- 不同点必有显式的乘法高度间隔。 -/
theorem spacing_unique (hk : 2 ≤ k) (hg : 0 < g) (hp : Nat.lcmUpto (k - 1) ∣ g)
    (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g])
    (h : envelope m n k) (h' : envelope m' n' k)
    (hu : 2 * (k - 1) ^ 2 * max (center n k) (center n' k) ≤
      spacing m n m' n' k g * min (center n k) (center n' k)) :
    m = m' ∧ n = n' := by
  apply same_slope hk hg hp hm hm' hx hy h h'
  obtain ⟨ha,hb⟩ := common_coef hp hx hy
  have hs : powers m n k m' n' := by simpa only [powers,ha,hb] using! h'.1
  have hd : center m k * center n' k ≡ center m' k * center n k
      [MOD 2 * spacing m n m' n' k g] := cross_both (((hx.mul_left' 2).add_right k).add_right 1)
        (((hy.mul_left' 2).add_right k).add_right 1)
  have hc := pow_pos (coef_pos n m k) 2
  have hl : k - 1 < center n k := by unfold center; omega
  have hl' : k - 1 < center n' k := by unfold center; omega
  have h₀ : 0 < k := by omega
  apply Nat.le_antisymm
  · apply ordered_mod h₀ hl _ hc h.1.1 h.1.2 hs.2 hd
    exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans
      (hu.trans (Nat.mul_le_mul_left _ (min_le_left _ _)))
  · apply ordered_mod h₀ hl' _ hc h.1.1 hs.2 h.1.2 hd.symm
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans
      (hu.trans (Nat.mul_le_mul_left _ (min_le_right _ _)))

variable {p p' : Observation k} {z z' : ℤ}

theorem Observation.root_spacing (hk : 2 ≤ k) (h : p.admissible z) (h' : p'.admissible z')
    (ha : p.a ≡ p'.a [MOD p.q.gcd p'.q]) (hb : p.b ≡ p'.b [MOD p.q.gcd p'.q])
    (hu : 2 * (k - 1) ^ 2 * max (center (p.rightStart z) k) (center (p'.rightStart z') k) ≤
      p.q.gcd p'.q * (p.centerGcd z).lcm (p'.centerGcd z') *
        min (center (p.rightStart z) k) (center (p'.rightStart z') k)) :
    p.leftStart z = p'.leftStart z' ∧ p.rightStart z = p'.rightStart z' ∧
      p.transfer p' z = z' := by
  rw [p.centerGcd_at h,p'.centerGcd_at h'] at hu
  obtain ⟨hf,he⟩ := (p.accepts_iff hk).mp h.1
  obtain ⟨hf',he'⟩ := (p'.accepts_iff hk).mp h'.1
  have hq : 0 < p.q := by have := p.valid.2.1; nlinarith
  obtain ⟨h₁,h₂⟩ := spacing_unique hk (Nat.gcd_pos_of_pos_left _ hq)
    (Nat.dvd_gcd p.valid.1 p'.valid.1) hf.1 hf'.1
    (compare_classes hf.2.1 hf'.2.1 ha) (compare_classes hf.2.2.1 hf'.2.2.1 hb) he he' hu
  exact ⟨h₁,h₂,by rw [transfer,h₁,h₂,h'.2]⟩

theorem Observation.root_overlap (hk : 2 ≤ k) (h : p.admissible z) (h' : p'.admissible z')
    (ha : p.a ≡ p'.a [MOD p.q.gcd p'.q]) (hb : p.b ≡ p'.b [MOD p.q.gcd p'.q])
    (hN : p.N ≤ 2 * p'.N) (hN' : p'.N ≤ 2 * p.N)
    (hg : 8 * (k - 1) ^ 2 ≤ p.q.gcd p'.q * (p.centerGcd z).lcm (p'.centerGcd z')) :
    p.leftStart z = p'.leftStart z' ∧ p.rightStart z = p'.rightStart z' ∧
      p.transfer p' z = z' := by
  apply root_spacing hk h h' ha hb
  obtain ⟨hl,hr⟩ := h.1.1.1.2.2.2
  obtain ⟨hl',hr'⟩ := h'.1.1.1.2.2.2
  have hw : max (center (p.rightStart z) k) (center (p'.rightStart z') k) ≤
      4 * min (center (p.rightStart z) k) (center (p'.rightStart z') k) := by
    rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le <;> apply le_min <;>
      linarith only [hl,hl',hr,hr',Nat.mul_le_mul_left k hN,Nat.mul_le_mul_left k hN']
  refine (Nat.mul_le_mul_left _ hw).trans ?_
  rw [← mul_assoc,show 2 * (k - 1)^2 * 4 = 8 * (k - 1)^2 by ring]
  exact Nat.mul_le_mul_right _ hg

end Erdos677.RatioGap
