module

public import LeanSmallProblems.Erdos677.BandEdge

/-!
# 成对允许差的共同实现与跨比例的计数下界
-/

@[expose] public section
namespace Erdos677.BandMarks
open Finset BandEdge

variable {C E K : ℝ} {U V d u v w p r : ℤ}

lemma side (hw : |(w : ℝ) - C| ≤ E) (hd : |(d : ℝ)| ≤ K) :
    |((w - d : ℤ) : ℝ) - C| ≤ E + K := by
  rw [Int.cast_sub]
  rw [abs_le] at hw hd ⊢
  constructor <;> linarith

/-- 反向可直接用两个实际命中整数。正向把两端各自唯一的倍数代回。 -/
theorem pinned (hK : 0 ≤ K) (hu : 2 * (E + K) < (U : ℝ))
    (hv : 2 * E < (V : ℝ)) (ha : U ∣ u) (hb : V ∣ v)
    (h₁ : |(u : ℝ) - C| ≤ E) (h₂ : |(v : ℝ) - C| ≤ E) (hd : |(d : ℝ)| ≤ K) :
    edge C E U V d ↔ d = v - u := by
  rw [star hv hb h₂]
  constructor
  · intro ht
    have := near_unique hu ha ht (h₁.trans (le_add_of_nonneg_right hK)) (side h₂ hd)
    omega
  intro ht
  rwa [show v - d = u by omega]

/-- 若已知相邻两个倍数跨过整个区间，其中不可能再出现该模数的倍数。 -/
theorem miss (hp : p ∣ r) (h₁ : (r : ℝ) < C - E) (h₂ : C + E < (r : ℝ) + p)
    (hw : |(w : ℝ) - C| ≤ E) : ¬ p ∣ w := by
  intro hh
  rw [abs_le] at hw
  have ht : (r : ℝ) < w := by linarith
  have hu : (w : ℝ) < (r : ℝ) + p := by linarith
  have hl : r < w := by exact_mod_cast ht
  have hh' : w < r + p := by exact_mod_cast hu
  have := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub hh hp)
  omega

/-- 两枚素数共用一个近倍数时，零差总会通过。 -/
theorem other {z : ℤ} (hu : U ∣ z) (hv : V ∣ z) (hz : |(z : ℝ) - C| ≤ E) :
    edge C E U V 0 := by
  exact ⟨z,hv,by rwa [sub_zero],hz⟩

/-- 每个比例有一枚专属缺项。凡不含它的测试都不能拒绝该比例。 -/
theorem count {ι β γ : Type*} {S : Finset ι} {T : Finset γ}
    {m : ι → β} {F : γ → Finset β} {reject : ι → γ → Prop} {b : ℕ}
    (hi : Set.InjOn m S) (hb : ∀ t ∈ T, (F t).card ≤ b)
    (hm : ∀ i ∈ S, ∀ t ∈ T, reject i t → m i ∈ F t)
    (hr : ∀ i ∈ S, ∃ t ∈ T, reject i t) : S.card ≤ T.card * b := by
  classical
  have hs : S.image m ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hp
    obtain ⟨t,ht,he⟩ := hr i hi'
    exact mem_biUnion.mpr ⟨t,ht,hm i hi' t ht he⟩
  rw [← card_image_iff.mpr hi]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ hb)

end Erdos677.BandMarks
