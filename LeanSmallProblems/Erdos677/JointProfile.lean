module

public import LeanSmallProblems.Erdos677.JointPartition

/-!
# 不预先规定标号的乘积刚性

用两侧实际出现的整数作共同标号。最终结论只限制不同取值个数和变化位置，
允许每个整数任意大。
-/

@[expose] public section
namespace Erdos677.JointProfile
open Finset CutPacking CutRatio JointJump
variable {k m n N W L : ℕ} {u v : ℕ → ℤ} {S T : Finset ℕ}

def colors (k : ℕ) (u v : ℕ → ℤ) := (Ioc 0 k).image u ∪ (Ioc 0 k).image v

theorem agree_ratio {u' v' : ℕ → ℤ}
    (hu : ∀ i ∈ Ioc 0 k, u i = u' i) (hv : ∀ i ∈ Ioc 0 k, v i = v' i) (m n : ℕ) :
    ratio m n k u v = ratio m n k u' v' := by
  rw [ratio,ratio,powers,powers,powers,powers]
  exact congrArg₂ (· / ·) (prod_congr rfl fun i hi ↦ by rw [hu i hi])
    (prod_congr rfl fun i hi ↦ by rw [hv i hi])

theorem rigid (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hl : JointInitial.small m n k W)
    (he : CutApply.height m n k N W) (hw : L * (2 * k) ≤ W)
    (hr : JointRank.enough (colors k u v).card L (2 * k * (Nat.log 2 (m + k) + 1)))
    (hu : flat k u S) (hv : flat k v T) (hs : S.card ≤ N) (ht : T.card ≤ N)
    (hb : total k u = total k v) (h : ratio m n k u v = 1) :
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0 := by
  let D := colors k u v
  have hU (i) (hi : i ∈ Ioc 0 k) : u i ∈ D := mem_union_left _ (mem_image_of_mem u hi)
  have hV (i) (hi : i ∈ Ioc 0 k) : v i ∈ D := mem_union_right _ (mem_image_of_mem v hi)
  let z : D → ℤ := Subtype.val
  let p (i : ℕ) : D := if hi : i ∈ Ioc 0 k then ⟨u i,hU i hi⟩ else
    ⟨u k,hU k (mem_Ioc.mpr ⟨hk,le_rfl⟩)⟩
  let q (i : ℕ) : D := if hi : i ∈ Ioc 0 k then ⟨v i,hV i hi⟩ else
    ⟨v k,hV k (mem_Ioc.mpr ⟨hk,le_rfl⟩)⟩
  have hp (i) (hi : i ∈ Ioc 0 k) : (z ∘ p) i = u i := by
    simp only [Function.comp_apply, p, dite_eq_left hi, z]
  have hq (i) (hi : i ∈ Ioc 0 k) : (z ∘ q) i = v i := by
    simp only [Function.comp_apply, q, dite_eq_left hi, z]
  have h₁ : JointPartition.changes k p S := by
    intro i ha hc hi
    apply Subtype.ext
    exact (hp i (mem_Ioc.mpr (by omega))).trans
      ((hu i ha hc hi).trans (hp (i - 1) (mem_Ioc.mpr (by omega))).symm)
  have h₂ : JointPartition.changes k q T := by
    intro i ha hc hi
    apply Subtype.ext
    exact (hq i (mem_Ioc.mpr (by omega))).trans
      ((hv i ha hc hi).trans (hq (i - 1) (mem_Ioc.mpr (by omega))).symm)
  have hc (j : D) : (∃ i ∈ Ioc 0 k, p i = j) ∨ (∃ i ∈ Ioc 0 k, q i = j) := by
    rcases mem_union.mp j.property with hj|hj
    · obtain ⟨i,hi,heq⟩ := mem_image.mp hj
      exact Or.inl ⟨i,hi,Subtype.ext ((hp i hi).trans heq)⟩
    · obtain ⟨i,hi,heq⟩ := mem_image.mp hj
      exact Or.inr ⟨i,hi,Subtype.ext ((hq i hi).trans heq)⟩
  have hz : z = 0 := JointPartition.unique hk hm hn hd hl he hw
    (by simpa only [Fintype.card_coe] using hr) h₁ h₂ hs ht hc
    ((sum_congr rfl hp).trans (hb.trans (sum_congr rfl hq).symm))
    ((agree_ratio hp hq m n).trans h)
  intro i hi
  exact ⟨(hp i hi).symm.trans (congrFun hz (p i)), (hq i hi).symm.trans (congrFun hz (q i))⟩

/-- 任意公共常数上叠加两组稀疏扰动。无需事先固定待消去的整数指数。 -/
theorem sparse (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hl : JointInitial.small m n k W)
    (he : CutApply.height m n k N W) (hw : L * (2 * k) ≤ W)
    (hr : JointRank.enough (colors k u v).card L (2 * k * (Nat.log 2 (m + k) + 1)))
    {c : ℤ} (hu : ∀ i ∈ Ioc 0 k, i ∉ S → u i = c) (hv : ∀ i ∈ Ioc 0 k, i ∉ T → v i = c)
    (hs : 2 * S.card ≤ N) (ht : 2 * T.card ≤ N)
    (hb : total k u = total k v) (h : ratio m n k u v = 1) :
    ∀ i ∈ Ioc 0 k, u i = 0 ∧ v i = 0 := by
  apply rigid hk hm hn hd hl he hw hr (outside hu) (outside hv) _ _ hb h
  · exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans
      (by simpa [two_mul] using hs))
  · exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans
      (by simpa [two_mul] using ht))

end Erdos677.JointProfile
