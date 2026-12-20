module

public import LeanSmallProblems.Erdos677.Optimum

/-!
# 没有全表大小条件时的候选数量

任意有限高度内，两个周期编号落在同一三角形内。
不限制高度时，一次真实实现就能给出无限多次实现。
-/

@[expose] public section
namespace Erdos677.Height.Plan
open Finset Signal
variable {m n k H : ℕ} {U : Plan k}

theorem count {S : Finset (ℕ × ℕ)}
    (hs : ∀ z ∈ S, z.2 + k ≤ z.1 ∧ z.1 ≤ H ∧ U.realizes z.1 z.2) :
    S.card * 2 ≤ (H / U.W + 1) * (H / U.W + 2) := by
  let q := H / U.W
  let T := (range (q + 1)).sigma (fun i ↦ range (i + 1))
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun z ↦ ⟨z.1 / U.W,z.2 / U.W⟩
  have hl : S.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨ha,hb,_⟩ := hs z hz
      exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          ((Nat.le_add_right _ k).trans ha)))⟩
    · intro z hz w hw he
      have hx := congrArg Sigma.fst he
      have hy := congrArg (fun v : Σ _ : ℕ, ℕ ↦ v.2) he
      obtain ⟨h₁,h₂⟩ := residues (hs z hz).2.2
      obtain ⟨h₃,h₄⟩ := residues (hs w hw).2.2
      apply Prod.ext
      · exact (Nat.mod_add_div _ _).symm.trans
          ((congrArg₂ (· + ·) (h₁.trans h₃.symm)
            (congrArg (U.W * ·) hx)).trans (Nat.mod_add_div _ _))
      · exact (Nat.mod_add_div _ _).symm.trans
          ((congrArg₂ (· + ·) (h₂.trans h₄.symm)
            (congrArg (U.W * ·) hy)).trans (Nat.mod_add_div _ _))
  refine (Nat.mul_le_mul_right 2 hl).trans_eq ?_
  unfold T
  simp only [card_sigma,card_range,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  unfold q
  ring

theorem infinite (hk : 0 < k) (hu : U.realizes m n) :
    {x | n + k ≤ x ∧ U.realizes x n ∧ ¬ large x n k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨x,hx,hs,hp,hl,_⟩ := Shadow.escape m n hk (N + 1)
  refine ⟨x,⟨hs,?_,hl⟩,hx⟩
  intro z hz
  rw [← hu z hz,Packets.packet,Packets.packet,Shadow.cells hp z hz]

/-- 任意谓词下，全体严格幂界等价于一个有界存在式的否定，也覆盖空集。 -/
theorem all_strict (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∀ m n, n + k ≤ m → U.realizes m n → P m n → limit k U.W < (m + 1) ^ k) ↔
    ¬ (∃ a ≤ limit k U.W / U.W, ∃ b ≤ limit k U.W / U.W,
      let x := U.right + U.W * a
      let y := U.left + U.W * b
      y + k ≤ x ∧ x ≤ limit k U.W ∧ U.realizes x y ∧
        P x y ∧ (x + 1) ^ k ≤ limit k U.W) := by
  rw [← finite_height (U := U) (limit k U.W) (fun x y ↦ P x y ∧ (x + 1) ^ k ≤ limit k U.W)]
  constructor
  · rintro h ⟨x,y,hs,_,hu,hp,hl⟩
    exact (h x y hs hu hp).not_ge hl
  · intro h x y hs hu hp
    by_contra! hl
    have ht := (Nat.le_self_pow hk.ne' (x + 1)).trans hl
    exact h ⟨x,y,hs,by omega,hu,hp,hl⟩

end Erdos677.Height.Plan
