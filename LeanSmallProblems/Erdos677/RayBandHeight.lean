module

public import LeanSmallProblems.Erdos677.RayScaleBand

/-!
# 高度下界使任意分母的尺度可以直接恢复

只须带中有一个候选的较大中心达到阈值，其他候选就全部与之相同。
真实碰撞只需 k² ≤ 3m，不另加分母下界。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {p q k b g u m n : ℕ}

/-- 比较 g 和 g−2 的平方。高度下界只加在已知候选上，
由此推出所有候选共用的 scaleFloor 足够高。 -/
theorem scaleBand.floor_height_of_prev (h : scaleBand p q k b g)
    (ht : (k - 1) * (k - 2) ≤ 6 * q * (q * (g - 1))) :
    (k - 1) * (k - 2) ≤ 6 * q * (q * scaleFloor q k b) := by
  suffices g - 1 ≤ scaleFloor q k b from
    ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this))
  by_contra! hgap
  have hb : b ≤ scaleFloor q k b ^ 2 := by
    have hh := (Nat.lt_succ_sqrt' (b - 1)).trans_le
      (Nat.pow_le_pow_left (le_max_right (k/q + 1) _) 2)
    change b - 1 < scaleFloor q k b ^ 2 at hh
    omega
  have h₂ := Nat.mul_le_mul_left (3 * q ^ 2)
    (hb.trans (Nat.pow_le_pow_left (by omega : scaleFloor q k b ≤ g - 2) 2))
  have hc := h.2.2.2.2
  rw [show g = g - 2 + 2 by omega] at hc
  rw [show g - 1 = g - 2 + 1 by omega] at ht
  linarith only [h₂,hc,ht]

/-- 可以使用任何给出足够高度的既有带内见证，不要求待检验的 u 也满足高度界。 -/
theorem scaleBand.read_all_of_center (h : scaleBand p q k b g)
    (hp : p.Coprime q) (h₄ : p ≤ 4 * q) (hc : 2 * k ^ 2 ≤ 3 * (p * g))
    (hu : scaleBand p q k b u) : readScale p q k b = u := by
  by_cases hq : k ≤ 6 * q
  · exact hu.read_of_length hp hq
  have hq₀ := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h.1)
  have h₁ : (k - 1) * (k - 2) + 6 * q ≤ k ^ 2 := by
    calc
      _ ≤ (k - 1) * k + k := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le k 2)) (by omega)
      _ = k ^ 2 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k), sq]
  have h₂ := Nat.mul_le_mul_right g h₄
  rw [mul_assoc] at h₂
  have h₃ : (k - 1) * (k - 2) ≤ 6 * (q * (g - 1)) := by
    rw [Nat.mul_sub q, mul_one]
    omega
  exact hu.read hp (h.floor_height_of_prev
    (h₃.trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ 6*q))))

theorem scaleBand.read_of_center (h : scaleBand p q k b g)
    (hp : p.Coprime q) (h₄ : p ≤ 4 * q) (hc : 2 * k ^ 2 ≤ 3 * (p * g)) :
    readScale p q k b = g :=
  h.read_all_of_center hp h₄ hc h

theorem scaleBand.unique_of_center (h : scaleBand p q k b g)
    (hp : p.Coprime q) (h₄ : p ≤ 4 * q) (hc : 2 * k ^ 2 ≤ 3 * (p * g))
    (hu : scaleBand p q k b u) : g = u :=
  (h.read_of_center hp h₄ hc).symm.trans (h.read_all_of_center hp h₄ hc hu)

/-- 任意指标族逐项可行即可共同实现。只有基础见证需要高度下界，
各项的单独见证可以在任意高度。空族同样适用。 -/
theorem scaleBand.family_iff_of_center {ι : Type*} (F : ι → ℕ → Prop)
    (hp : p.Coprime q) (h₄ : p ≤ 4 * q) :
    (∃ g, scaleBand p q k b g ∧ 2 * k ^ 2 ≤ 3 * (p * g) ∧ ∀ i, F i g) ↔
      (∃ g, scaleBand p q k b g ∧ 2 * k ^ 2 ≤ 3 * (p * g)) ∧
        ∀ i, ∃ u, scaleBand p q k b u ∧ F i u := by
  constructor
  · rintro ⟨g,hg,hc,hf⟩
    exact ⟨⟨g,hg,hc⟩,fun i ↦ ⟨g,hg,hf i⟩⟩
  · rintro ⟨⟨g,hg,hc⟩,h⟩
    refine ⟨g,hg,hc,fun i ↦ ?_⟩
    obtain ⟨u,hu,hf⟩ := h i
    rw [hg.unique_of_center hp h₄ hc hu]
    exact hf

/-- 已知一个足够高的基础见证后，全体条件唯一共同可行等价于逐项可行。 -/
theorem scaleBand.unique_family_of_center {ι : Type*} (h : scaleBand p q k b g)
    (hp : p.Coprime q) (h₄ : p ≤ 4 * q) (hc : 2 * k ^ 2 ≤ 3 * (p * g))
    (F : ι → ℕ → Prop) :
    (∃! u, scaleBand p q k b u ∧ ∀ i, F i u) ↔
      ∀ i, ∃ u, scaleBand p q k b u ∧ F i u := by
  constructor
  · rintro ⟨u,⟨hu,hf⟩,_⟩ i
    exact ⟨u,hu,hf i⟩
  · intro hf
    obtain ⟨v,hv,_,hf'⟩ :=
      (scaleBand.family_iff_of_center F hp h₄).mpr ⟨⟨g,h,hc⟩,hf⟩
    exact ⟨v,⟨hv,hf'⟩,fun u hu ↦
      (h.unique_of_center hp h₄ hc hu.1).symm.trans (h.unique_of_center hp h₄ hc hv)⟩

/-- 真实碰撞中，既约方向、长度和周期系数直接确定中心尺度。
k² < 2m 特别满足所需的高度下界。 -/
theorem scale_read_of_height (hk : 3 ≤ k) (hm : n + k ≤ m)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hp : p.Coprime q) (hh : k ^ 2 ≤ 3 * m)
    (he : lcmInterval m k = lcmInterval n k) :
    readScale p q k (first p q k (coef n m k) (coef m n k)) = g := by
  obtain ⟨h₄,hg⟩ := scaleBand_of_collision hk hm hx hy he
  exact hg.read_of_center hp h₄ (by rw [← hx]; unfold center; omega)

end Erdos677.Ray
