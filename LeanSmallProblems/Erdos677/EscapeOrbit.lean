module

public import LeanSmallProblems.Erdos677.EscapePeriod

/-!
# 传递作用、等势纤维与降长度的障碍

不把边界的满射、传递性或约化分离当成无条件结论。
把几何输入写成明确的等变条件，以下是有限集上的推论。
-/

@[expose] public section
namespace Erdos677.EscapeOrbit
open Finset Function

variable {S T : Type*} {f : S → T}

/-- 给定两点，可同时置换源与靶，把第一点送往第二点且保持 f。 -/
def symmetric (f : S → T) : Prop :=
  ∀ x y, ∃ (g : Equiv.Perm S) (h : Equiv.Perm T),
    g x = y ∧ ∀ z, f (g z) = h (f z)

theorem same_fiber (hs : symmetric f) (ho : Surjective f) (u v : T) :
    Nonempty ({x // f x = u} ≃ {x // f x = v}) := by
  obtain ⟨x,rfl⟩ := ho u
  obtain ⟨y,rfl⟩ := ho v
  obtain ⟨g,h,hg,he⟩ := hs x y
  have ht : f y = h (f x) := hg ▸ he x
  refine ⟨⟨fun z => ⟨g z, by rw [he,z.property,ht]⟩,
    fun z => ⟨g.symm z, h.injective (by rw [← he,g.apply_symm_apply,z.property,ht])⟩,?_,?_⟩⟩
  · intro z; ext; exact g.symm_apply_apply _
  · intro z; ext; exact g.apply_symm_apply _

theorem size [Fintype S] [Fintype T] [Nonempty T]
    (hs : symmetric f) (ho : Surjective f) :
    Fintype.card T ∣ Fintype.card S := by
  classical
  let u := Classical.arbitrary T
  refine ⟨Fintype.card {x // f x = u},?_⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  calc
    _ = ∑ _v : T, Fintype.card {x // f x = u} := by
      apply sum_congr rfl
      intro v _
      exact Fintype.card_congr (Classical.choice (same_fiber hs ho v u))
    _ = _ := by simp

theorem fixed_target (ho : Surjective f)
    (hi : ∀ x y, ∃ g : Equiv.Perm S, g x = y ∧ ∀ z, f (g z) = f z) :
    Subsingleton T := by
  constructor
  intro u v
  obtain ⟨x,rfl⟩ := ho u
  obtain ⟨y,rfl⟩ := ho v
  obtain ⟨g,hg,he⟩ := hi x y
  exact (he x).symm.trans (congrArg f hg)

theorem shorter {k p l : ℕ} (hlt : l < k)
    (hp : k < 2 * p) (hd : l ∣ k) : l < p := by
  obtain ⟨a,he⟩ := hd
  have ha : 2 ≤ a := by
    by_contra! h
    have := Nat.mul_le_mul_left l (show a ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left l ha
  omega

theorem obstruction [Fintype S] [Fintype T] {k p l : ℕ}
    (hk : Fintype.card S = k) (ht : Fintype.card T = l)
    (hl : 1 < l) (hlt : l < k) (hp : k < 2 * p)
    (hs : symmetric f) (ho : Surjective f)
    (hi : l < p → ∀ x y, ∃ g : Equiv.Perm S, g x = y ∧ ∀ z, f (g z) = f z) :
    False := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hd := size hs ho
  rw [hk,ht] at hd
  have h := Fintype.card_le_one_iff_subsingleton.mpr
    (fixed_target ho (hi (shorter hlt hp hd)))
  omega

end Erdos677.EscapeOrbit
