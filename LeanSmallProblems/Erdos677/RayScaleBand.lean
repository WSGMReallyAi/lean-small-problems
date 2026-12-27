module

public import LeanSmallProblems.Erdos677.RayBound
public import LeanSmallProblems.Erdos677.RayRootUnit

/-!
# 固定方向的双侧平方界和任意共同尺度条件

两中心同奇偶，既约方向上不同合法尺度的间隔至少为二。
若 k ≤ 6q，双侧平方界已足以将尺度固定，其他任意条件可逐项检验。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {p q k g u v m n b : ℕ}

/-- b 可以直接取首次越界整数。只需保留居中后的最小值、奇偶性和双侧界。 -/
def scaleBand (p q k b g : ℕ) : Prop :=
  k < q * g ∧ p * g % 2 = (k + 1) % 2 ∧ q * g % 2 = (k + 1) % 2 ∧
    b ≤ g ^ 2 ∧ 3 * (q * g) ^ 2 < 3 * q ^ 2 * b + 2 * (k - 1) * (k - 2)

theorem scaleBand_of_collision (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (he : lcmInterval m k = lcmInterval n k) :
    p ≤ 4 * q ∧ scaleBand p q k (first p q k (coef n m k) (coef m n k)) g := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < q * g by rw [← hy]; unfold center; omega)
  have h := center_le_four (by omega : 0 < k) hm he.dvd
  rw [hx,hy,← mul_assoc] at h
  have hd := bracket hk (by omega : n < m) (coef_pos _ _ _) ((exact_ratio _ _ _).mp he) hx hy
  rw [hy] at hd
  refine ⟨Nat.le_of_mul_le_mul_right h hg, ?_, ?_, ?_, hd⟩
  all_goals
    first | rw [← hx] | rw [← hy]
    unfold center
    omega

private theorem band_gap (hgap : u + 2 ≤ v) (hb : b ≤ u ^ 2)
    (hc : 3 * (q * v) ^ 2 < 3 * q ^ 2 * b + 2 * (k - 1) * (k - 2))
    (h : (k - 1) * (k - 2) ≤ 6 * q * (q * u)) : False := by
  have h₁ := Nat.pow_le_pow_left (Nat.mul_le_mul_left q hgap) 2
  have h₂ := Nat.mul_le_mul_left (3 * q ^ 2) hb
  nlinarith only [h₁,h₂,h,hc, Nat.zero_le (q ^ 2)]

/-- 弱形式也允许较小的 q，只需较小候选自身满足相应高度下界。 -/
theorem scaleBand.no_larger (hp : p.Coprime q) (hu : scaleBand p q k b u)
    (hv : scaleBand p q k b v) (h : (k - 1) * (k - 2) ≤ 6 * q * (q * u)) :
    v ≤ u := by
  obtain ⟨_,hu₁,hu₂,hb,_⟩ := hu
  obtain ⟨_,hv₁,hv₂,_,hc⟩ := hv
  by_contra! hlt
  have hgap : u + 2 ≤ v := by
    by_contra! hn
    have he : v = u + 1 := by omega
    rw [he, mul_add, mul_one] at hv₁ hv₂
    have hd := (Nat.dvd_gcd (show 2 ∣ p by omega) (show 2 ∣ q by omega)).trans hp.gcd_eq_one.dvd
    omega
  exact band_gap hgap hb hc h

theorem scaleBand.height (h : scaleBand p q k b g) (hq : k ≤ 6 * q) :
    (k - 1) * (k - 2) ≤ 6 * q * (q * g) :=
  Nat.mul_le_mul (by omega) ((Nat.sub_le k 2).trans h.1.le)

theorem scaleBand.unique (hp : p.Coprime q) (hq : k ≤ 6 * q)
    (hu : scaleBand p q k b u) (hv : scaleBand p q k b v) : u = v :=
  Nat.le_antisymm (hv.no_larger hp hu (hv.height hq)) (hu.no_larger hp hv (hu.height hq))

def scaleFloor (q k b : ℕ) := max (k / q + 1) (Nat.sqrt (b - 1) + 1)

def readScale (p q k b : ℕ) : ℕ :=
  let a := scaleFloor q k b
  if p * a % 2 = (k + 1) % 2 ∧ q * a % 2 = (k + 1) % 2 then a else a + 1

/-- 无需输入起点剩余类。只在整数平方根给出的下界及其后继之间作奇偶选择。 -/
theorem scaleBand.read (hp : p.Coprime q) (h : scaleBand p q k b g)
    (hd : (k - 1) * (k - 2) ≤ 6 * q * (q * scaleFloor q k b)) : readScale p q k b = g := by
  obtain ⟨hy,h₁,h₂,hb,hc⟩ := h
  have hq := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hy)
  have hg := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hy)
  have ha : scaleFloor q k b ≤ g := by
    apply max_le
    · rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hq, mul_comm g q]
      exact hy
    · rw [Nat.add_one_le_iff, Nat.sqrt_lt, ← sq]
      have := pow_pos hg 2
      omega
  have hb' : b ≤ scaleFloor q k b ^ 2 := by
    have hh := (Nat.lt_succ_sqrt' (b - 1)).trans_le
      (Nat.pow_le_pow_left (le_max_right (k / q + 1) _) 2)
    change b - 1 < scaleFloor q k b ^ 2 at hh
    omega
  have hi : g < scaleFloor q k b + 2 := lt_of_not_ge fun h ↦ band_gap h hb' hc hd
  unfold readScale
  dsimp only
  split
  · rename_i h
    by_contra hn
    have he : g = scaleFloor q k b + 1 := by omega
    rw [he,mul_add,mul_one] at h₁ h₂
    have := (Nat.dvd_gcd (show 2 ∣ p by omega) (show 2 ∣ q by omega)).trans hp.gcd_eq_one.dvd
    omega
  · rename_i h
    have hn : scaleFloor q k b ≠ g := by
      intro he
      exact h (he.symm ▸ And.intro h₁ h₂)
    omega

theorem scaleBand.read_of_length (hp : p.Coprime q) (h : scaleBand p q k b g)
    (hk : k ≤ 6 * q) : readScale p q k b = g := by
  apply h.read hp
  have hq := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h.1)
  have hy : k < q * scaleFloor q k b := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hq]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  exact Nat.mul_le_mul (by omega) ((Nat.sub_le k 2).trans hy.le)

/-- 允许无限多个条件，索引为空时也保留基础可行性。 -/
theorem scaleBand.family_iff {ι : Type*} (F : ι → ℕ → Prop)
    (hp : p.Coprime q) (hq : k ≤ 6 * q) :
    (∃ g, scaleBand p q k b g ∧ ∀ i, F i g) ↔
      (∃ g, scaleBand p q k b g) ∧ ∀ i, ∃ g, scaleBand p q k b g ∧ F i g := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨⟨g,hg⟩,fun i ↦ ⟨g,hg,h i⟩⟩
  · rintro ⟨⟨g,hg⟩,h⟩
    refine ⟨g,hg,fun i ↦ ?_⟩
    obtain ⟨u,hu,hf⟩ := h i
    rw [hg.unique hp hq hu]
    exact hf

/-- 任一高层方向命中足以触发唯一性。无需素性、互素模数或三条不同的线。 -/
theorem scaleBand.direction {d : ℕ} (h : scaleBand p q k b g)
    (hp : p.Coprime q) (h₁ : q < p) (h₂ : p ≤ 4 * q)
    (hd : k ≤ d) (hu : d ∣ p - q ∨ d ∣ p + q) :
    readScale p q k b = g := by
  apply h.read_of_length hp
  rcases hu with hm | hm
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) hm
    omega
  · have := Nat.le_of_dvd (show 0 < p + q by omega) hm
    omega

/-- 真实碰撞时直接从固定数据读出 g，允许平移或反射方向。 -/
theorem scale_direction {d : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : p.Coprime q) (hd : k ≤ d) (hu : d ∣ p - q ∨ d ∣ p + q)
    (he : lcmInterval m k = lcmInterval n k) :
    readScale p q k (first p q k (coef n m k) (coef m n k)) = g := by
  obtain ⟨hupp,hb⟩ := scaleBand_of_collision hk hm hx hy he
  have hlt := Nat.lt_of_mul_lt_mul_right
    (show q * g < p * g by rw [← hx, ← hy]; unfold center; omega)
  exact hb.direction hp hlt hupp hd hu

end Erdos677.Ray
